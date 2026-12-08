-- Prove2me | Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T00:04:01.045632+00:00
-- url     : https://prove2.me/theorems/ccb9f512-3e8e-55f4-8b25-1fbab1a59f7f
-- title:
--   Exists Haar GLReal Points Density Det Inv
-- statement:
--   Definitions and structural lemmas for Exists Haar GLReal Points Density Det Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHaarGLRealPointsDensityDetInv.lean

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
namespace GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def dL (x : Lie E a) : ℝ := LinearMap.det ((lmul x : Lie E a →L[ℝ] Lie E a) : Lie E a →ₗ[ℝ] Lie E a)
theorem lmul_add (x y : Lie E a) : lmul (x + y) = lmul x + lmul y := by
  ext z : 1
  exact Matrix.add_mul (Matrix.of x) (Matrix.of y) (Matrix.of z)
theorem lmul_smul (c : ℝ) (x : Lie E a) : lmul (c • x) = c • lmul x := by
  ext z : 1
  exact Matrix.smul_mul c (Matrix.of x) (Matrix.of z)
def lmulL : Lie E a →ₗ[ℝ] (Lie E a →L[ℝ] Lie E a) where
  toFun := lmul
  map_add' := lmul_add
  map_smul' := lmul_smul
open scoped ENNReal NNReal
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
def jG (y : glG E a) : Lie E a := toL y.1.val
def rho (x : Lie E a) : ℝ≥0∞ := ENNReal.ofReal (|dL x|⁻¹)
def muG [MeasurableSpace (glG E a)] (ν : MeasureTheory.Measure (Lie E a)) : MeasureTheory.Measure (glG E a) :=
  (ν.withDensity rho).comap jG
section Haar
variable [MeasurableSpace (glG E a)] [BorelSpace (glG E a)] (ν : Measure (Lie E a)) [hν : ν.IsAddHaarMeasure]
end Haar
end GlobalTheory.GLHaar


