-- Prove2me | solution 1 for GlobalTheory.KeyPow.Test.isLieBasis_of_isDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:59:21.238434+00:00
-- url     : https://prove2.me/submissions/0cd4b11f-d76f-4234-9bd5-1e332ea141be

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_6f.hex_db.Thm_GlobalTheory_isDiff_sum_smul_of_isLieComb
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test
namespace GlobalTheory.KeyPow.Test
theorem _root_.solution (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g)
    (h₁ : ∀ v, IsTangent v → ∃! w, u.IsDiff w v) (h₂ : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) {c : ℂ} (hc : c ≠ 0)
    (v : Fin P.g → (epsR ℂ ⟶ P.A)) (ht : ∀ i, IsTangent (v i)) (hd : ∀ i, u.IsDiff (Pi.single i c) (v i)) :
    IsLieBasis v := by
  have := P.isAb.comm
  obtain ⟨e₁, e₂, -⟩ := LieComb.lieComb_algebra ℂ P.A P.g v ht
  have key : ∀ (d : Fin P.g → ℂ) w, IsLieComb d v w → u.IsDiff (c • d) w := fun d w h => by
    have := isDiff_sum_smul_of_isLieComb P.A P.isAb P.L _ _ u v (fun i => Pi.single i c) d w ht hd h
    convert this using 1
    funext k
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  refine ⟨ht, fun w hw => ?_⟩
  obtain ⟨z, hz, hu⟩ := h₁ w hw
  obtain ⟨w', hw', -⟩ := e₁ (c⁻¹ • z)
  have e := key _ _ hw'
  rw [smul_inv_smul₀ hc] at e
  obtain rfl : w' = w := (h₂ z).unique ⟨e₂ _ _ hw', e⟩ ⟨hw, hz⟩
  refine ⟨_, hw', fun d h => ?_⟩
  rw [← hu _ (key d _ h), inv_smul_smul₀ hc]
end GlobalTheory.KeyPow.Test
