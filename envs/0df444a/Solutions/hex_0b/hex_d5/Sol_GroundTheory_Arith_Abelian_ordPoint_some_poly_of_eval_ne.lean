-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.ordPoint_some_poly_of_eval_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:56.929131+00:00
-- url     : https://prove2.me/submissions/d08afd93-9af2-4fcb-9ba0-aae413b0abb4

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_0b.hex_16.Thm_GroundTheory_Arith_Abelian_aeval_genX
import Theorems.hex_f8.hex_f3.Thm_GroundTheory_Arith_Abelian_aeval_genX_eq_zero_iff
import Theorems.hex_85.hex_22.Thm_GroundTheory_Arith_Abelian_valuationPoint_eq_exp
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
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
variable (E)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x₀ y₀ : F} (h : E.toAffine.Nonsingular x₀ y₀) {p : F[X]}
    (hp : p.eval x₀ ≠ 0) :
    ordPoint E (.some x₀ y₀ h) (algebraMap F[X] E.toAffine.FunctionField p) = 0 := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  have hne : algebraMap F[X] E.toAffine.FunctionField p ≠ 0 := by
    rw [← aeval_genX]; exact (aeval_genX_eq_zero_iff E p).not.mpr hp0
  have hnot : algebraMap F[X] E.toAffine.CoordinateRing p ∉ (heightOneOfNonsingular h).asIdeal := by
    intro hmem
    have := XYIdeal_le_ker h.1 hmem
    rw [RingHom.mem_ker] at this
    apply hp
    rw [← this]
    show _ = evalPoint h.1 (AdjoinRoot.mk _ (C p))
    rw [evalPoint_mk, evalEval_C]
  have hv : valuationPoint E (.some x₀ y₀ h) (algebraMap F[X] E.toAffine.FunctionField p) = 1 := by
    show (heightOneOfNonsingular h).valuation _ _ = 1
    rw [IsScalarTower.algebraMap_apply F[X] E.toAffine.CoordinateRing E.toAffine.FunctionField,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    exact hnot
  have h2 := valuationPoint_eq_exp E (.some x₀ y₀ h) hne
  rw [hv, ← exp_zero, exp_inj] at h2
  linarith
end GroundTheory.Arith.Abelian
