-- Prove2me | solution 2 for GlobalTheory.T.exists_const_mul_eq_generator_factorial_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:39.034366+00:00
-- url     : https://prove2.me/submissions/e53a06d7-4cad-4a5d-9555-159ccb596183

import Mathlib
import Definitions.hex_02.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqGeneratorFactorialBase
import Mathlib
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_d3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulEqGeneratorFactorialBaseStatement
import Theorems.hex_a0.hex_a8.Thm_GlobalTheory_GlobalVerticalUnit_exists_const_mul_eq_gen
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K] (X : Over (Sp R)) (Y : Scheme.{0}) (φ : Y ⟶ X.left) (p : Y ⟶ Sp K) (M : LB X.left) (c : LB.Gen (M.pull φ)), Smooth X.hom → QuasiCompact X.hom → GeometricallyConnected X.hom → IsPullback φ p X.hom (spMap (algebraMap R K)) → M.IsLB → c.IsGen → ∃ (a : Kˣ) (u : LB.Gen M), u.IsGen ∧ ∀ (i : M.ι) (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), φ (r z) ∈ M.U i → (gm (r ≫ φ) z (M.U i) (u.s i)).val = gs (r ≫ p) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom (a : K)) * (gm r z ((M.pull φ).U fun _ => i) (c.s fun _ => i)).val := by
  first | exact @GlobalTheory.GlobalVerticalUnit.exists_const_mul_eq_gen | exact GlobalTheory.GlobalVerticalUnit.exists_const_mul_eq_gen | (intros; apply GlobalTheory.GlobalVerticalUnit.exists_const_mul_eq_gen <;> assumption)
end _root_.GlobalTheory.T
