-- Prove2me | Definitions.hex_3b.hex_c4.Def_WeilConjectures_CurveTrace_TwistConstantCompositumCurve
-- name    : WeilConjectures_CurveTrace_TwistConstantCompositumCurve
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:54.132182+00:00
-- url     : https://prove2.me/theorems/3bc476c8-dbe9-59f7-b1d5-dec7f5f76aca
-- title:
--   The constant compositum of a function field is a curve over its constant field
-- statement:
--   For a function field $F_0$ over a finite field and a finite extension $E$ of its constant field, the compositum $F_0E$ is an algebra over $E$ (`constantCompositumConstantsAlgebra`), and is a function field of one variable over $E$ in the sense of `AlgebraicCurve.IsCurveOver`.
-- source:
--   Rosen, Number Theory in Function Fields, Ch. 8 (constant field extensions); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.Subring.Pointwise
import Mathlib.Data.Finsupp.SMul
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_49.hex_05.Def_WeilConjectures_CurveTrace_TwistConstantCompositum
import Definitions.hex_86.hex_63.Def_WeilConjectures_CurveTrace_TwistKaehlerBaseEquiv

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The constant compositum of a function field is a curve over its constant field -/

noncomputable section
set_option autoImplicit false
open IntermediateField AlgebraicCurve KaehlerDifferential
namespace WeilConjectures.CurveTrace.Twist
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [Field F₀] [Field F]
  [Algebra k F₀] [Algebra k K] [Algebra k F] [Algebra F₀ F] [Algebra K F]
  [IsScalarTower k F₀ F] [IsScalarTower k K F] (E : IntermediateField k K) [Finite E]

abbrev constantCompositumConstantsAlgebra : Algebra E (constantCompositum (F₀ := F₀) (F := F) E) :=
  (constantsToCompositum (F₀ := F₀) (F := F) E).toRingHom.toAlgebra
local instance constantCompositumCurveConstantsAlgebra :
    Algebra E (constantCompositum (F₀ := F₀) (F := F) E) := constantCompositumConstantsAlgebra E
local instance constantCompositumCurveBaseTower : IsScalarTower k E (constantCompositum (F₀ := F₀) (F := F) E) :=
  IsScalarTower.of_algHom (constantsToCompositum E)

variable [IsCurveOver k F₀] (hfg : ∃ s : Finset F₀, adjoin k (s : Set F₀) = ⊤)

end WeilConjectures.CurveTrace.Twist


