-- Prove2me | Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- name    : GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:17.258466+00:00
-- url     : https://prove2.me/theorems/38ef565b-1193-5506-ba32-32f4b497c9b8
-- title:
--   Divisors Translate
-- statement:
--   Definitions and structural lemmas for Divisors Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/DivisorsTranslate.lean

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Theorems.hex_f0.hex_2c.Thm_GroundTheory_Arith_Abelian_transcendental_genX
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some


set_option autoImplicit false
namespace GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
noncomputable def constPoint :
    W.toAffine.Point →+ (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  Point.map (W' := W) (Algebra.ofId F W.toAffine.FunctionField)
theorem constPoint_some {x y : F} (h : W.toAffine.Nonsingular x y) :
    ∃ h' : (W.baseChange W.toAffine.FunctionField).toAffine.Nonsingular
      (algebraMap F W.toAffine.FunctionField x) (algebraMap F W.toAffine.FunctionField y),
      constPoint W (.some x y h) = .some _ _ h' :=
  ⟨_, rfl⟩
variable [W.IsElliptic]
omit [DecidableEq F] [W.IsElliptic] in

theorem exists_algebraMap_eq_of_isAlgebraic [IsAlgClosed F] {u : W.toAffine.FunctionField}
    (hu : IsAlgebraic F u) : ∃ c : F, algebraMap F W.toAffine.FunctionField c = u := by
  have hint := hu.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp (natDegree_eq_of_degree_eq_some hdeg)
  exact ⟨c, hc⟩
theorem constPoint_ne_genericPoint (R : W.toAffine.Point) : constPoint W R ≠ genericPoint W := by
  cases R with
  | zero => exact fun h => Point.some_ne_zero _ (h.symm.trans (map_zero _))
  | some x y h =>
    obtain ⟨h', e⟩ := constPoint_some W h
    rw [e, genericPoint, Ne, Point.some.injEq]
    intro hxy
    exact transcendental_genX W (hxy.1 ▸ isAlgebraic_algebraMap x)
theorem genericPoint_add_constPoint_ne_zero (R : W.toAffine.Point) :
    genericPoint W + constPoint W R ≠ 0 := by
  intro h
  apply constPoint_ne_genericPoint W (-R)
  rw [map_neg, eq_comm, ← add_eq_zero_iff_eq_neg]
  exact h
theorem exists_translate_eq (R : W.toAffine.Point) :
    ∃ h : (W.baseChange W.toAffine.FunctionField).toAffine.Nonsingular
      (xOf _ (genericPoint W + constPoint W R)) (yOf _ (genericPoint W + constPoint W R)),
      genericPoint W + constPoint W R = .some _ _ h :=
  eq_some_xOf_yOf _ (genericPoint_add_constPoint_ne_zero W R)
theorem transcendental_xOf_translate [IsAlgClosed F] (R : W.toAffine.Point) :
    Transcendental F (xOf _ (genericPoint W + constPoint W R)) := by
  intro halg
  obtain ⟨h, e⟩ := exists_translate_eq W R
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isAlgebraic W halg
  set u := xOf _ (genericPoint W + constPoint W R)
  set v := yOf _ (genericPoint W + constPoint W R)
  have heq := (equation_iff _ _).mp h.1
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at heq
  have hvalg : IsAlgebraic F v := by
    refine ⟨X ^ 2 + C (W.a₁ * c + W.a₃) * X - C (c ^ 3 + W.a₂ * c ^ 2 + W.a₄ * c + W.a₆), ?_, ?_⟩
    · intro h0
      have := congrArg natDegree h0
      rw [natDegree_zero] at this
      have h2 : (X ^ 2 + C (W.a₁ * c + W.a₃) * X -
          C (c ^ 3 + W.a₂ * c ^ 2 + W.a₄ * c + W.a₆) : F[X]).natDegree = 2 := by
        compute_degree!
      omega
    · simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, hc]
      linear_combination heq
  obtain ⟨d, hd⟩ := exists_algebraMap_eq_of_isAlgebraic W hvalg
  have hcd : W.toAffine.Nonsingular c d := by
    have h' := h
    rw [← hc, ← hd] at h'
    exact (W.toAffine.baseChange_nonsingular (f := Algebra.ofId F W.toAffine.FunctionField)
      (algebraMap F _).injective c d).mp h'
  have hS : genericPoint W + constPoint W R = constPoint W (.some c d hcd) := by
    rw [e]
    obtain ⟨h'', e''⟩ := constPoint_some W hcd
    rw [e'']
    simp only [Point.some.injEq]
    exact ⟨hc.symm, hd.symm⟩
  apply constPoint_ne_genericPoint W (.some c d hcd - R)
  rw [map_sub, ← hS, add_sub_cancel_right]
noncomputable def translate [IsAlgClosed F] (R : W.toAffine.Point) :
    W.toAffine.FunctionField →ₐ[F] W.toAffine.FunctionField :=
  liftPoint W (exists_translate_eq W R).choose.1 (transcendental_xOf_translate W R)
variable [IsAlgClosed F]
local notation "ι" => algebraMap F (WeierstrassCurve.Affine.FunctionField
  (WeierstrassCurve.toAffine W))
end GroundTheory.Arith.Abelian


