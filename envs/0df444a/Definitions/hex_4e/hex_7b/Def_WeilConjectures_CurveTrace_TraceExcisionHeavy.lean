-- Prove2me | Definitions.hex_4e.hex_7b.Def_WeilConjectures_CurveTrace_TraceExcisionHeavy
-- name    : WeilConjectures_CurveTrace_TraceExcisionHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:47:31.538824+00:00
-- url     : https://prove2.me/theorems/4e7b4d53-25c7-55f3-8e27-07ac56b19829
-- title:
--   The excision sequence of $\mathbb Z/n$-module sheaves is short exact
-- statement:
--   For sheaves and for complexes of sheaves of $\mathbb Z/n$-modules, $0\to j'_!j'^{*}\to\mathrm{id}\to i_{Z*}i_Z^{*}\to0$ is short exact. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_2d.hex_cb.Thm_WeilConjectures_CurveTrace_Trace_excisionOpenComplex_shortExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The excision sequence of $\mathbb Z/n$-module sheaves is short exact -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients FrameClass.DerivedLocal CoefficientFibre

set_option backward.isDefEq.respectTransparency.types false

variable {Z U U' : Scheme.{0}} (iZ : Z ⟶ U) [IsClosedImmersion iZ] (j' : U' ⟶ U)
  [IsOpenImmersion j'] (hcompl : Set.range iZ.base = (Set.range j'.base)ᶜ)

section Lambda

variable (n : ℕ)

theorem excisionSheafΛ_shortExact (F : Sheaves U n) : (excisionSheafΛ iZ j' hcompl n F).ShortExact := by
  have h := ShortComplex.shortExact_of_iso (excisionSheafΛForgetIso iZ j' hcompl n F).symm
    (WeilConjectures.CurveTrace.Trace.excisionOpenComplex_shortExact iZ j' hcompl ((forgetFunctor U n).obj F))
  exact
    { exact := (ShortComplex.exact_map_iff_of_faithful _ (forgetFunctor U n)).1 h.exact
      mono_f := (forgetFunctor U n).mono_of_mono_map h.mono_f
      epi_g := (forgetFunctor U n).epi_of_epi_map h.epi_g }

theorem excisionΛ_shortExact (G : CochainComplex (Sheaves U n) ℤ) :
    (excisionΛ iZ j' hcompl n G).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro q
  refine ShortComplex.shortExact_of_iso ?_ (excisionSheafΛ_shortExact iZ j' hcompl n (G.X q))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · simp [excisionΛ, Functor.mapHomologicalComplexIdIso]
    exact Category.id_comp _
  · simp [excisionΛ, Functor.mapHomologicalComplexIdIso]
    exact ((Category.id_comp _).trans (Category.id_comp _)).trans (Category.comp_id _).symm

end Lambda

end WeilConjectures.CurveTrace.Trace


