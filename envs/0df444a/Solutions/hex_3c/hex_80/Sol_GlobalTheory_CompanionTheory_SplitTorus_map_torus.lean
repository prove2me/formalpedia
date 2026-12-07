-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTorus.map_torus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:51:48.040242+00:00
-- url     : https://prove2.me/submissions/4f0a5397-1560-40fe-baab-ea40aa88ade5

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_11.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionTorusEquivariant
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_67.hex_cf.Thm_GroundTheory_LocalField_map_mul_left_eq_smul
import Theorems.hex_55.hex_9d.Thm_GroundTheory_LocalField_modulus_mul
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.modulus_one



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTorus
open Ad3.K.GL2LocalData
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitTorus
theorem _root_.solution (χ : AddChar F Circle) {s : F} (hs : s ≠ 0) :
    Measure.map (Prod.map (fun x : F => s * x) (fun x : F => s⁻¹ * x)) (muS χ) = muS χ := by
  have e1 : MeasurableEmbedding (fun x : F => s * x) := (Homeomorph.mulLeft₀ s hs).measurableEmbedding
  have e2 : MeasurableEmbedding (fun x : F => s⁻¹ * x) :=
    (Homeomorph.mulLeft₀ s⁻¹ (inv_ne_zero hs)).measurableEmbedding
  have hm : (modulus s)⁻¹ * (modulus s⁻¹)⁻¹ = 1 := by
    rw [← mul_inv, ← modulus_mul, mul_inv_cancel₀ hs, modulus_one, inv_one]
  rw [← Measure.map_prod_map _ _ e1.measurable e2.measurable,
    map_mul_left_eq_smul _ hs, map_mul_left_eq_smul _ (inv_ne_zero hs),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, hm, one_smul]
end GlobalTheory.CompanionTheory.SplitTorus
