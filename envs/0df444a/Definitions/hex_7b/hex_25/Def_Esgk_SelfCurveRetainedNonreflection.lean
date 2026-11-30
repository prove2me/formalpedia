-- Prove2me | Definitions.hex_7b.hex_25.Def_Esgk_SelfCurveRetainedNonreflection
-- name    : Esgk_SelfCurveRetainedNonreflection
-- status  : Definition
-- author  : @mysticflounder
-- created : 2026-10-16T05:03:07.291863+00:00
-- url     : https://prove2.me/theorems/7b2586fa-75f3-4ad5-9bcf-aa0bed75c721
-- title:
--   The chosen irreducible polynomial of a supporting curve
-- statement:
--   This packages the polynomial chosen for the second curve in prepared incidence data together with its proof of irreducibility.

-- Extracted dependency interfaces and their necessary proofs.
import Definitions.hex_b4.hex_35.Def_Esgk_AuxiliaryIncidenceDeletion
import Definitions.hex_1c.hex_a2.Def_Esgk_IrreduciblePlaneAffineIsometryTransport
import Definitions.hex_f4.hex_1b.Def_Esgk_IrreduciblePlaneFunctionField
import Definitions.hex_d9.hex_ad.Def_Esgk_PlaneHorizontalReflection
import Definitions.hex_1e.hex_30.Def_LeanFormalizations_PachDeZeeuw_AlgebraicPrelim
import Definitions.hex_30.hex_e6.Def_LeanFormalizations_PachDeZeeuw_Basic
import Definitions.hex_cf.hex_56.Def_LeanFormalizations_PachDeZeeuw_Bezout
import Mathlib

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 as described in the repository LICENSE.
-/


namespace Esgk

open EuclideanGeometry
open PachDeZeeuw (PreparedBipartiteInput Point4)
open PachDeZeeuw.Algebraic (PlaneCurveZeroSet SingularPointSet)

noncomputable def preparedSecondCurveIrreducible
    {d : ℕ} (X : PreparedBipartiteInput d) : IrreduciblePlanePolynomial ℝ :=
  { polynomial := preparedSecondCurvePolynomial X
    irreducible := preparedSecondCurvePolynomial_irreducible X }


end Esgk


