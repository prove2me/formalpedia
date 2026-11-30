-- Prove2me | Definitions.hex_df.hex_6b.Def_Esgk_MaximallyCircularAuxiliaryCodegree
-- name    : Esgk_MaximallyCircularAuxiliaryCodegree
-- status  : Definition
-- author  : @mysticflounder
-- created : 2026-10-16T04:57:56.109147+00:00
-- url     : https://prove2.me/theorems/df6b2a9e-2fe7-4e36-9c0d-02f41cd2a9ec
-- title:
--   Auxiliary point-pair and curve-pair incidence
-- statement:
--   This defines the auxiliary incidence relation between a pair of points and a pair of curve labels in a prepared bipartite configuration.

-- Extracted dependency interfaces and their necessary proofs.
import Definitions.hex_b4.hex_35.Def_Esgk_AuxiliaryIncidenceDeletion
import Definitions.hex_86.hex_ee.Def_Esgk_FiniteIncidenceCodegreeBound
import Definitions.hex_f4.hex_1b.Def_Esgk_IrreduciblePlaneFunctionField
import Definitions.hex_1e.hex_30.Def_LeanFormalizations_PachDeZeeuw_AlgebraicPrelim
import Definitions.hex_ff.hex_cf.Def_LeanFormalizations_PachDeZeeuw_AuxiliaryCurves
import Definitions.hex_30.hex_e6.Def_LeanFormalizations_PachDeZeeuw_Basic
import Definitions.hex_1f.hex_80.Def_LeanFormalizations_PachDeZeeuw_CurveInterface
import Mathlib

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


noncomputable section

open scoped Classical

namespace Esgk

open PachDeZeeuw (PreparedBipartiteInput auxCurve)
open PachDeZeeuw.Algebraic (PlanePoly PlaneCurveZeroSet)
open IrreduciblePlanePolynomial

 
def auxPointPairCurveIncidence {d : ℕ} (X : PreparedBipartiteInput d)
    (pq : X.P₂ × X.P₂) (ij : X.P₁ × X.P₁) : Prop :=
  encodedAuxPoint
      ((pq.1 : PachDeZeeuw.Algebraic.Point2),
        (pq.2 : PachDeZeeuw.Algebraic.Point2)) ∈ auxCurve X ij.1 ij.2


end Esgk


