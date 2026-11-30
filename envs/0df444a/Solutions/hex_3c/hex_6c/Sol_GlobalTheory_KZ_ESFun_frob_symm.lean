-- Prove2me | solution 1 for GlobalTheory.KZ.ESFun.frob_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:48.582224+00:00
-- url     : https://prove2.me/submissions/05441218-49cc-485b-a969-e890fb8509ea

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalPowerUnitsTowerClosureProperties
import Definitions.hex_c2.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunctionStatement
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevelStatement
import Definitions.hex_ae.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimesStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerHeckeProductInvariantPrincipalLevelStatement
import Definitions.hex_58.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerGaloisActionPreservesGammaLevelStatement
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionTowerUnitGroupStableSlashGaloisStatement
import Definitions.hex_3a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KroneckerRatioReducesToConstModValuationStatement
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelFunctionsIntermediateFieldStatement
import Definitions.hex_00.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerJInvariantTranscendentalStatement
import Definitions.hex_42.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootOfUnityCloseOfPowReducesOneStatement
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraKummerModularUnit
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ESFun
namespace GlobalTheory.KZ.ESFun
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] (q : ℕ) (hq : 0 < q) (s : Ω ≃ₐ[ℚ] Ω)
    (V : ValuationSubring Ω) (hs : ∀ x ∈ V, s x ∈ V ∧ V.valuation (s x - x ^ q) < 1) :
    ∀ x ∈ V, s.symm x ∈ V := by
  intro x hx
  by_contra hy
  have hy0 : s.symm x ≠ 0 := by intro h; apply hy; rw [h]; exact V.zero_mem
  have h1 : ¬ V.valuation (s.symm x) ≤ 1 := by rwa [V.valuation_le_one_iff]
  have hpos : 0 < V.valuation (s.symm x) := by rw [zero_lt_iff]; simpa using hy0
  have hyinv : V.valuation (s.symm x)⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ hpos]; exact not_le.1 h1
  have hyV : (s.symm x)⁻¹ ∈ V := (V.valuation_le_one_iff _).1 hyinv.le
  obtain ⟨_, h2⟩ := hs _ hyV
  have h3 : V.valuation ((s.symm x)⁻¹ ^ q) < 1 := by
    rw [map_pow]; exact pow_lt_one₀ zero_le' hyinv hq.ne'
  have h4 : V.valuation (s (s.symm x)⁻¹) < 1 := by
    have e : s (s.symm x)⁻¹ = (s (s.symm x)⁻¹ - (s.symm x)⁻¹ ^ q) + (s.symm x)⁻¹ ^ q := by ring
    rw [e]; exact Valuation.map_add_lt _ h2 h3
  rw [map_inv₀, AlgEquiv.apply_symm_apply, map_inv₀] at h4
  have hx0 : x ≠ 0 := by intro h; apply hy0; simp [h]
  have hxpos : 0 < V.valuation x := by rw [zero_lt_iff]; simpa using hx0
  rw [inv_lt_one₀ hxpos] at h4
  exact absurd ((V.valuation_le_one_iff _).2 hx) (not_le.2 h4)
end GlobalTheory.KZ.ESFun
