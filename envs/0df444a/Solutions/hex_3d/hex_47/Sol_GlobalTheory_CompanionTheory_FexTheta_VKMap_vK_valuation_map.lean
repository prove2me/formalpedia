-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.VKMap.vK_valuation_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:26:46.518607+00:00
-- url     : https://prove2.me/submissions/9d3f70c7-1938-45d2-baaf-a5fc35d0cc82

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_2d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceEmbeddingPropertiesStatement
import Definitions.hex_b2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationVectorHomomorphism
import Theorems.hex_81.hex_21.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_order_unitCoordinate_mul
import Theorems.hex_60.hex_2e.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_order_unitCoordinate_field_datum
import Theorems.hex_22.hex_41.Thm_GlobalTheory_CompanionTheory_FexTheta_VKMap_vK_apply
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.VKMap
variable {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.VKMap
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
  ∀ (c : HeckeCharacter K) (M : ∀ v : Pl, LM c v), AdmM M →
    (∀ (κ : Kˣ) (v : Pl), vK M κ v = ord ((k1 (M v) κ : (Qv v)ˣ) : Qv v)) ∧ (∀ κ : Kˣ, vK M κ ∈ Tm M) ∧
      ∀ a b : Kˣ, vK M (a * b) = vK M a + vK M b := by
  intro K _ _ hK c M hM
  refine ⟨vK_apply hK M hM, ?_, ?_⟩
  · intro κ v hv
    by_contra hs
    exact hv ((vK_apply hK M hM κ v).trans (order_unitCoordinate_field_datum hK (M v) (hM.1 v) hs κ))
  · intro a b
    ext v
    rw [Finsupp.add_apply, vK_apply hK M hM, vK_apply hK M hM, vK_apply hK M hM]
    exact order_unitCoordinate_mul hK (M v) (hM.1 v) a b
end GlobalTheory.CompanionTheory.FexTheta.VKMap
