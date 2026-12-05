-- Prove2me | Definitions.hex_3a.hex_1d.Def_WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessDevissageMainHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:19:14.087189+00:00
-- url     : https://prove2.me/theorems/3a1d51d6-21d7-5b12-9247-6ce597649f22
-- title:
--   Generic constancy from degree three
-- statement:
--   Under the hypotheses `NormalizationFiniteHyp` and `RadicialSmoothHyp`, `DescLcc i0 n 3` holds (`descLcc_three`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c1.hex_23.Def_WeilConjectures_HigherDirectImage_SpLccHeavy
import Definitions.hex_28.hex_de.Def_WeilConjectures_TraceFormula_FinitenessDevissageBaseHeavy
import Definitions.hex_68.hex_81.Def_WeilConjectures_TraceFormula_FinitenessDevissageMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic constancy from degree three -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek WeilConjectures.HigherDirectImage.Sp

set_option backward.isDefEq.respectTransparency.types false

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  (n : ℕ)

attribute [instance] TrivData.finite TrivData.etale TrivData.integral TrivData.fin

variable [IsDomain A] [IsIntegrallyClosed A]

section LES

variable {Y X X' : Scheme.{0}} (f : Y ⟶ X) (g : X' ⟶ X)
  {S : ShortComplex (SmallEtaleAbelianSheaf Y)} (hS : S.ShortExact)
  {Ω Ω' : Type} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ X'} {t : Spec (.of Ω') ⟶ X'}
  (β : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s) (q : ℕ)

end LES

section Main

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] (hn : IsUnit (n : A))

omit [IsIntegrallyClosed A] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] in
include K hn in

theorem descLcc_three : DescLcc i0 n 3 := by
  intro L hL hnL
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  refine ⟨1, one_ne_zero, fun q hq ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 3 := ⟨q - 3, by omega⟩
  exact isFiniteLocallyConstant_pullback _ (isFiniteLocallyConstant_of_sp
    (finiteStalks_shriek K i0 L hL n hn hnL k) (spBijective_shriek K i0 L hL n hn hnL k))

end Main

end WeilConjectures.TraceFormula.Finiteness


