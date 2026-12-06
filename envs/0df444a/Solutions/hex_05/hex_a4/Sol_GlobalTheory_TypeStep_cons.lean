-- Prove2me | solution 1 for GlobalTheory.TypeStep.cons
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:02:18.630008+00:00
-- url     : https://prove2.me/submissions/6b74fd20-347f-4447-9a79-713a74522f5b

import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_39.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenIsCompactParahoricGLCompletionStatement
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperTriangularGLMulDetInvStatement
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Definitions.hex_a2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricCharacterMulOfTameStatement
import Definitions.hex_45.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypeDimensionAndLocalIntegralsDegreeOne
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_TypeStep_bDA_inv
import Theorems.hex_af.hex_b1.Thm_GlobalTheory_TypeStep_bDA_mul
import Theorems.hex_41.hex_83.Thm_GlobalTheory_TypeStep_chiP_mul
import Theorems.hex_b4.hex_5b.Thm_GlobalTheory_TypeStep_lev_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
noncomputable section
open GlobalTheory GlobalTheory.TypeStep
variable {F : Type} [Field F] (O : Subring F) (ϖ : F) (nrm : AbsoluteValue F ℝ) (δ : Fˣ →* ℂˣ) {r c : ℕ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : GL (Fin r) F × GL (Fin c) F →* (V ≃ₗᵢ[ℂ] V)) (v₀ : V)
variable {O ϖ nrm δ ρ v₀}
theorem solution (hgrp : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c)
    (hlam : ∀ k k' : GL (Fin (r + c)) F, k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c →
      lamJ δ (k * k') = lamJ δ k * lamJ δ k')
    (hfix : ∀ q : GL (Fin (r + c)) F, q ∈ parJ O ϖ r c → bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 →
      ρ (levA q, levD q) v₀ = v₀ ∧ chiP nrm δ q = lamJ δ q)
    {p p' k k' : GL (Fin (r + c)) F} (hp : bDA (p : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0)
    (hp' : bDA (p' : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0) (hk : k ∈ parJ O ϖ r c) (hk' : k' ∈ parJ O ϖ r c)
    (e : p * k = p' * k') :
    (chiP nrm δ p * lamJ δ k) • ρ (levA p, levD p) v₀ = (chiP nrm δ p' * lamJ δ k') • ρ (levA p', levD p') v₀ := by
  obtain ⟨q, rfl⟩ : ∃ q, p = p' * q := ⟨p'⁻¹ * p, by simp⟩
  have hq : bDA (q : Matrix (Fin (r + c)) (Fin (r + c)) F) = 0 := by
    have := bDA_mul (bDA_inv hp') hp
    simpa using this
  have hkq : k' = q * k := (mul_left_cancel (a := p') (by rw [← mul_assoc]; exact e)).symm
  have hqJ : q ∈ parJ O ϖ r c := by
    have : q = k' * k⁻¹ := by rw [hkq]; simp
    rw [this]
    exact (hgrp _ _ hk' (hgrp _ _ hk hk).2).1
  obtain ⟨h1, h2⟩ := hfix q hqJ hq
  rw [chiP_mul nrm δ hp' hq, lev_mul hp' hq, hkq, hlam _ _ hqJ hk, map_mul]
  show (chiP nrm δ p' * chiP nrm δ q * lamJ δ k) • (ρ (levA p', levD p')) ((ρ (levA q, levD q)) v₀) = _
  rw [h1, h2, mul_assoc]
