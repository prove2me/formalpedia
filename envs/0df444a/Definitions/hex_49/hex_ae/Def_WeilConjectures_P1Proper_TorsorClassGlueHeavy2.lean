-- Prove2me | Definitions.hex_49.hex_ae.Def_WeilConjectures_P1Proper_TorsorClassGlueHeavy2
-- name    : WeilConjectures_P1Proper_TorsorClassGlueHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:33.32256+00:00
-- url     : https://prove2.me/theorems/49ae1d44-b611-5eb7-be5b-ffc909c54db7
-- title:
--   Every section of the quotient is realized by a finite étale torsor
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. For $M$ finite and $S_2$ injective, every $s\in S_3(X)$ has a finite étale $M$-torsor $P$ over $X$ with a realization over $s$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.P1Proper.TorsorClass.compat_y` (imported as a statement).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01LH), relative glueing, p. 2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_59.hex_d9.Thm_WeilConjectures_P1Proper_TorsorClass_compat_y

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Every section of the quotient is realized by a finite étale torsor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

section Pieces

variable [Finite M] {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
  [Injective S.X₂] (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op (topEtale X))))

include hS in

theorem exists_real_global :
    ∃ P : FEtTorsor X M, Nonempty (Real S e s (U := topEtale X) P) := by
  obtain ⟨y, hy⟩ := exists_glue_family S.X₂ (jV hS e s) (jV_cov hS e s)
    (fun V ↦ (RV hS e s V).y) (fun V V' Y a b hab ↦ WeilConjectures.P1Proper.TorsorClass.compat_y hS e s V V' Y a b hab)
  refine ⟨glueTorsor hS e s, ⟨{ y := y, g_y := ?_, act_y := fun m ↦ ?_ }⟩⟩
  · refine eq_of_family S.X₃ (jV hS e s) (jV_cov hS e s) fun V ↦ ?_
    rw [← NatTrans.naturality_apply, hy, (RV hS e s V).g_y, map_map_apply, map_map_apply,
      toTop_unique (projE (UV V) (PV hS e s V) ≫ openHom (U := topEtale X) V.1)
        (jV hS e s V ≫ projE (topEtale X) (glueTorsor hS e s))]
  · refine eq_of_family S.X₂ (jV hS e s) (jV_cov hS e s) fun V ↦ ?_
    rw [map_map_apply, jV_act, ← map_map_apply, hy, (RV hS e s V).act_y, map_add, fcst_map, hy]

end Pieces

end WeilConjectures.P1Proper.TorsorClass


