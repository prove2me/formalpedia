-- Prove2me | Definitions.hex_63.hex_ac.Def_WeilConjectures_TraceFormula_ProjP1NInduction
-- name    : WeilConjectures_TraceFormula_ProjP1NInduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:39:00.364661+00:00
-- url     : https://prove2.me/theorems/63aca788-8f93-553a-9934-0509662bc311
-- title:
--   Torsion sheaves and the closed point of a strict henselization
-- statement:
--   Torsion sheaves are stable under isomorphism and contain zero sheaves; the pushforward of an injective resolution along `P1W.π` is concentrated in degrees $\ge0$; `iO` is the closed point of $\operatorname{Spec}\mathcal O^{sh}_t$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_df.hex_4a.Def_WeilConjectures_TraceFormula_ExactResolutionLift
import Definitions.hex_d7.hex_40.Def_WeilConjectures_TraceFormula_ProjP1N
import Definitions.hex_5a.hex_ac.Def_WeilConjectures_TraceFormula_ProjResGlue
import Definitions.hex_93.hex_eb.Def_WeilConjectures_TraceFormula_ProjTorsionRq

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Torsion sheaves and the closed point of a strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

lemma isTorsionSheaf_of_iso {Z : Scheme.{0}} {A B : SmallEtaleAbelianSheaf Z} (e : A ≅ B)
    (hA : HenselPair.IsTorsionSheaf A) : HenselPair.IsTorsionSheaf B := by
  intro U s
  have h := LocTors.map e.hom (hA U (e.inv.hom.app (op U) s))
  have hs : e.hom.hom.app (op U) (e.inv.hom.app (op U) s) = s := by
    rw [← comp_app, e.inv_hom_id]
    rfl
  rwa [hs] at h

lemma isTorsionSheaf_of_isZero {Z : Scheme.{0}} {A : SmallEtaleAbelianSheaf Z} (h : IsZero A) :
    HenselPair.IsTorsionSheaf A :=
  isTorsionSheaf_of_nsmul_id one_pos (h.eq_of_src _ _)

section Push

variable {W : Scheme.{0}} [CompactSpace W] [QuasiSeparatedSpace W]
  {F : SmallEtaleAbelianSheaf (P1W W)} (R : InjectiveResolution F)

/-- The pushforward of an injective resolution is concentrated in degrees `≥ 0`. Registered as an instance. -/
instance isStrictlyGE_push : CochainComplex.IsStrictlyGE ((cxPush (P1W.π W)).obj R.cochainComplex) 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact (smallEtalePushforward _).map_isZero (R.cochainComplex.isZero_of_isStrictlyGE 0 i hi)

end Push

section OSh

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (t : Spec (.of Ω) ⟶ Spec (.of A))

/-- The closed point of the spectrum of the strict henselization at `t`. -/
abbrev iO : Spec (.of (OSh t ⧸ IsLocalRing.maximalIdeal (OSh t))) ⟶ Spec (OSh t) :=
  HenselPair.specMk (IsLocalRing.maximalIdeal (OSh t))

end OSh

end WeilConjectures.TraceFormula.Proj


