-- Prove2me | Definitions.hex_af.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunction
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:01.905094+00:00
-- url     : https://prove2.me/theorems/afb1314c-35a2-51ba-9325-1b503083941a
-- title:
--   Exists Continuous Cos Sq Angle Function
-- statement:
--   Definitions and structural lemmas for Exists Continuous Cos Sq Angle Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousCosSqAngleFunction.lean

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM)
namespace GlobalTheory.CurveDens
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {V L L' : X.Modules} {r : ℕ} (h : Met p σ V r)
def frameImg (l : L ⟶ V) (c : Chart L 1) {W : X.Opens} (hW : W ≤ c.U) : Γ(V, W) :=
  l.app W (resM L hW (c.e 0))
def cosRatio (l : L ⟶ V) (l' : L' ⟶ V) (c : Chart L 1) (c' : Chart L' 1) (y : CxPts p σ) : ℝ :=
  ‖h.form (frameImg l' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U))
    (frameImg l c (inf_le_left : c.U ⊓ c'.U ≤ c.U)) y‖ ^ 2 /
  ((h.form (frameImg l c (inf_le_left : c.U ⊓ c'.U ≤ c.U))
      (frameImg l c (inf_le_left : c.U ⊓ c'.U ≤ c.U)) y).re *
    (h.form (frameImg l' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U))
      (frameImg l' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U)) y).re)
end GlobalTheory.CurveDens


