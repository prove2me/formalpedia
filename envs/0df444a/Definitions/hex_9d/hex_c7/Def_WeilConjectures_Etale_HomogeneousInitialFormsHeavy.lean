-- Prove2me | Definitions.hex_9d.hex_c7.Def_WeilConjectures_Etale_HomogeneousInitialFormsHeavy
-- name    : WeilConjectures_Etale_HomogeneousInitialFormsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:10.600318+00:00
-- url     : https://prove2.me/theorems/9dc79eb1-a27c-599b-8fd6-e746cd607059
-- title:
--   A complete ring with noetherian quotient is noetherian
-- statement:
--   Let $T$ be a ring and $J$ a finitely generated ideal such that $T$ is $J$-adically complete and $T/J$ is noetherian. Then $T$ is noetherian (`isNoetherianRing_of_isAdicComplete`), via the associated graded ring and initial forms.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_HomogeneousInitialForms`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 05GH; Atiyah–Macdonald, Prop. 10.25; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Theorems.hex_d7.hex_06.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_of_isAdicComplete_span
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A complete ring with noetherian quotient is noetherian -/

noncomputable section

open MvPolynomial

namespace WeilConjectures.Etale.HenselNoeth

universe u v

section Main

variable {T : Type u} [CommRing T]

theorem isNoetherianRing_of_isAdicComplete (J : Ideal T) (hJ : J.FG) [IsAdicComplete J T]
    [IsNoetherianRing (T ⧸ J)] : IsNoetherianRing T := by
  obtain ⟨s, rfl⟩ := hJ
  have e : Ideal.span (s : Set T) = Ideal.span (Set.range (fun i : s ↦ (i : T))) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have : IsAdicComplete (Ideal.span (Set.range (fun i : s ↦ (i : T)))) T := e ▸ ‹_›
  have : IsNoetherianRing (T ⧸ Ideal.span (Set.range (fun i : s ↦ (i : T)))) := e ▸ ‹_›
  exact isNoetherianRing_of_isAdicComplete_span (fun i : s ↦ (i : T))

end Main

end WeilConjectures.Etale.HenselNoeth


