-- Prove2me | Definitions.hex_62.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFiniteLcc
-- name    : WeilConjectures_CurveTrace_PerfectFiniteLcc
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:30.962656+00:00
-- url     : https://prove2.me/theorems/622fe9d4-b0a7-50ca-b8f3-6639e47584a3
-- title:
--   Finiteness of the third term; connected smooth curves are integral
-- statement:
--   For a short exact sequence of étale sheaves, finiteness of $H^q$ of the middle term and of $H^{q+1}$ of the first gives finiteness of $H^q$ of the third. A connected scheme smooth of relative dimension $1$ over a field is integral.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_2d.hex_d1.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficients
import Definitions.hex_82.hex_9c.Def_WeilConjectures_TraceFormula_FinitenessCdCurveTorsion
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom
import Theorems.hex_49.hex_44.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness of the third term; connected smooth curves are integral -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

theorem finite_H_third {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
    (q : ℕ) [Finite (S.X₂.H q)] [Finite (S.X₁.H (q + 1))] : Finite (S.X₃.H q) := by
  have : Finite (Sheaf.H.map S.g q).range :=
    Finite.of_surjective _ (Sheaf.H.map S.g q).rangeRestrict_surjective
  have : Finite (bdry hS q).ker := by rwa [bdry_ker hS q]
  have : Finite (bdry hS q).range := Subtype.finite
  exact finite_of_finite_ker_range (bdry hS q)

theorem integral_of_connected_smooth_curve {Y : Scheme.{0}} [ConnectedSpace Y]
    {k : Type} [Field k] (d : Y ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension 1 d] : IsIntegral Y := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian d
  apply isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
  intro x
  let eΓ := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (CommRingCat.of k), ⊤) := MulEquiv.isDomain k eΓ.toMulEquiv
  have : IsIntegrallyClosed Γ(Spec (CommRingCat.of k), ⊤) :=
    IsIntegrallyClosed.of_equiv eΓ.symm
  exact (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk d x).1

variable [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

end WeilConjectures.CurveTrace


