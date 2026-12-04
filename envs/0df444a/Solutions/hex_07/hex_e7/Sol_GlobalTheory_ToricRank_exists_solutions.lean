-- Prove2me | solution 1 for GlobalTheory.ToricRank.exists_solutions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:31:41.580773+00:00
-- url     : https://prove2.me/submissions/fbd50db0-b4f7-43a2-b9de-1924f23bd052

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_9a.hex_1b.Thm_GlobalTheory_ToricRank_exists_mul_mul_eq_smul
import Theorems.hex_1c.hex_e0.Thm_GlobalTheory_ToricRank_exists_mul_eq_smul_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open Matrix
namespace GlobalTheory.ToricRank
theorem _root_.solution {V : Type} (F : Type) [CommRing V] [IsDomain V] [Field F] [Algebra V F]
    [IsFractionRing V F] (π : V) (hπ : ¬ IsUnit π) (hd : ∀ c : V, c ≠ 0 → ∃ n, c ∣ π ^ n)
    {s r g h : Type} [Fintype s] [DecidableEq s] [Fintype r] [DecidableEq r] [Fintype g] [Fintype h]
    (B : Matrix g h V) (Φ : Matrix s r V) (hΦ : ∀ u, u ᵥ* Φ = 0 → u = 0)
    (hC : ∀ n, ∃ (C : Matrix r g V) (D : Matrix g r V) (Z : Matrix s h V),
      C * D = 1 ∧ Φ * C * B = π ^ (n + 1) • Z) :
    ∃ (W : Matrix s g V) (N : Matrix g s V), W * B = 0 ∧ (W * N).det ≠ 0 := by
  obtain ⟨c, P, hc, hP⟩ := exists_mul_mul_eq_smul F B
  obtain ⟨d, Ψ, hd0, hΨ⟩ := exists_mul_eq_smul_one F Φ hΦ
  obtain ⟨n, y, hy⟩ := hd (c * d) (mul_ne_zero hc hd0)
  obtain ⟨C, D, Z, hCD, hZ⟩ := hC n
  refine ⟨c • (Φ * C) - Φ * C * B * P, D * Ψ, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_assoc (Φ * C) B P, Matrix.mul_assoc (Φ * C) (B * P) B, hP, Matrix.smul_mul,
      Matrix.mul_smul, sub_self]
  · have e : (c • (Φ * C) - Φ * C * B * P) * (D * Ψ) = (c * d) • (1 - π • (y • (Z * P * (D * Ψ)))) := by
      rw [Matrix.sub_mul, hZ, Matrix.smul_mul, Matrix.mul_assoc Φ, ← Matrix.mul_assoc C, hCD, Matrix.one_mul, hΨ,
        Matrix.smul_mul, Matrix.smul_mul, smul_sub, smul_smul, smul_smul, smul_smul, pow_succ, hy]
      congr 2
      ring
    rw [e, Matrix.det_smul]
    refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hc hd0)) fun h0 => hπ ?_
    have h1 := (Ideal.Quotient.mk (Ideal.span {π})).map_det (1 - π • (y • (Z * P * (D * Ψ))))
    have h2 : (Ideal.Quotient.mk (Ideal.span {π})).mapMatrix (1 - π • (y • (Z * P * (D * Ψ)))) = 1 := by
      rw [map_sub, map_one, sub_eq_self]
      ext i j
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π))
    rw [h0, h2, map_zero, Matrix.det_one, eq_comm, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at h1
    exact isUnit_of_dvd_one h1
end GlobalTheory.ToricRank
