-- Prove2me | Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
-- name    : GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:07.978341+00:00
-- url     : https://prove2.me/theorems/5a1757d4-dde4-5171-8adb-d9bfc2c7d5b4
-- title:
--   Differential Constant
-- statement:
--   Definitions and structural lemmas for Differential Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/DifferentialConstant.lean

import Mathlib
import Definitions.hex_dd.hex_80.Def_GroundTheory_GlobalFields_ComplexMultiplication_Differential
import Definitions.hex_10.hex_83.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialSeparable
import Theorems.hex_0c.hex_36.Thm_GroundTheory_Arith_Abelian_map_translate_genericPoint
import Theorems.hex_84.hex_01.Thm_GroundTheory_Arith_Abelian_translate_inj
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_2f.hex_42.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential
import Theorems.hex_af.hex_b9.Thm_GroundTheory_Global_isogenyPullback_invariantDifferential_eq_smul
import Theorems.hex_42.hex_78.Thm_GroundTheory_Global_kpush_omegaAt
import Theorems.hex_58.hex_f7.Thm_GroundTheory_Global_kpush_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply


set_option autoImplicit false
namespace GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F : Type u} [Field F]
section Const
variable [DecidableEq F] (E : WeierstrassCurve F) {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
theorem omegaAt_constMap (R : E.toAffine.Point) : omegaAt E (constMap E L R) = 0 := by
  rcases R with _ | ⟨x, y, h⟩
  · exact omegaAt_zero E
  · refine omegaAt_some_eq E _ ?_ ?_ <;> rw [smul_zero] <;> exact (D_coeff _).symm
end Const
section Points
variable (E : WeierstrassCurve F) [E.IsElliptic]
theorem infinite_points [IsAlgClosed F] : Infinite E.toAffine.Point := by
  have key : ∀ x : F, ∃ y : F, E.toAffine.Equation x y := by
    intro x
    set q : F[X] := X ^ 2 + C (E.a₁ * x + E.a₃) * X - C (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)
    have hq : q.degree = 2 := by simp only [q]; compute_degree!
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q (by rw [hq]; decide)
    refine ⟨y, ?_⟩
    rw [equation_iff]
    simp only [q, IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hy
    linear_combination hy
  choose y hy using key
  refine Infinite.of_injective
    (fun x => (Point.some x (y x) (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (hy x)) :
      E.toAffine.Point)) ?_
  intro a b h
  simp only [Point.some.injEq] at h
  exact h.1
end Points
section AlgClosed
variable [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F} [E.IsElliptic] [E'.IsElliptic]
theorem translate_isogCoeff (φ : Isogeny E E') (R : E.toAffine.Point) :
    translate E R (isogCoeff φ) = isogCoeff φ := by
  have h1 := isogenyPullback_invariantDifferential_eq_smul φ
  rw [isogenyPullback_invariantDifferential] at h1
  have h2 := congrArg (kpush (translate E R)) h1
  rw [kpush_omegaAt, Isogeny.map_translate, omegaAt_add, omegaAt_constMap, add_zero, h1,
    kpush_smul, invariantDifferential, kpush_omegaAt, map_translate_genericPoint, omegaAt_add] at h2
  have h3 : omegaAt E (constPoint E R) = 0 := omegaAt_constMap E R
  rw [h3, add_zero] at h2
  exact (smul_left_injective _ (invariantDifferential_ne_zero E) h2).symm
theorem exists_isogCoeff_eq_algebraMap (φ : Isogeny E E') :
    ∃ a : F, algebraMap F E.toAffine.FunctionField a = isogCoeff φ := by
  set K := E.toAffine.FunctionField
  set c := isogCoeff φ
  by_contra hne
  have hc : Transcendental F c := fun halg => hne (exists_algebraMap_eq_of_isAlgebraic' halg)
  have : FiniteDimensional F⟮c⟯ K := finiteDimensional_adjoin_of_transcendental E hc
  have hfix : ∀ R : E.toAffine.Point, ∀ z ∈ F⟮c⟯, translate E R z = z := by
    intro R z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact translate_isogCoeff φ R
    | algebraMap x => exact (translate E R).commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let T : E.toAffine.Point → (K →ₐ[F⟮c⟯] K) := fun R =>
    { (translate E R).toRingHom with
      commutes' := fun r => hfix R r r.2 }
  have hT : Function.Injective T := by
    intro R S h
    exact translate_inj E (AlgHom.ext fun f => DFunLike.congr_fun h f)
  have hfin : Finite E.toAffine.Point := Finite.of_injective T hT
  exact (not_finite_iff_infinite.mpr (infinite_points E)) hfin
noncomputable def isogConst (φ : Isogeny E E') : F :=
  (exists_isogCoeff_eq_algebraMap φ).choose
theorem exists_homCoeff_eq_algebraMap (Q : isogHom E E') :
    ∃ a : F, algebraMap F E.toAffine.FunctionField a = homCoeff E E' Q := by
  by_cases hQ : Q = 0
  · exact ⟨0, by rw [hQ, map_zero, map_zero]⟩
  · exact exists_isogCoeff_eq_algebraMap (isogOfHom Q hQ)
variable (E E') in

noncomputable def homConst : isogHom E E' →+ F where
  toFun Q := (exists_homCoeff_eq_algebraMap Q).choose
  map_zero' := (algebraMap F E.toAffine.FunctionField).injective (by
    rw [(exists_homCoeff_eq_algebraMap (0 : isogHom E E')).choose_spec, map_zero, map_zero])
  map_add' Q₁ Q₂ := (algebraMap F E.toAffine.FunctionField).injective (by
    rw [(exists_homCoeff_eq_algebraMap (Q₁ + Q₂)).choose_spec, map_add, map_add,
      (exists_homCoeff_eq_algebraMap Q₁).choose_spec, (exists_homCoeff_eq_algebraMap Q₂).choose_spec])
end AlgClosed
end GroundTheory.Global


