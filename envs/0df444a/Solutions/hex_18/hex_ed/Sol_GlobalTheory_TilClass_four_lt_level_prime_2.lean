-- Prove2me | solution 2 for GlobalTheory.TilClass.four_lt_level_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:23:29.733632+00:00
-- url     : https://prove2.me/submissions/4a020217-6bf6-42c9-822e-9aa89d4a508b

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TilClass
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) : 4 < Pr.T u := by
  set M := Pr.cond * (Pr.g 0 * Pr.g 1) ^ 2 with hM
  obtain ⟨z, hz⟩ := hPr.piT_cong u
  have h1 : X.conjO (Pr.piT u) - 1 = (M : 𝓞 X.E) * X.conjO z := by
    have := congrArg X.conjO hz
    rwa [map_sub, map_one, map_mul, map_natCast] at this
  have h2 : ((M : ℤ) : 𝓞 X.E) ∣ (((Pr.T u : ℤ) - 1 : ℤ) : 𝓞 X.E) := by
    refine ⟨z * X.conjO (Pr.piT u) + X.conjO z, ?_⟩
    push_cast
    rw [← hPr.piT_norm u]
    linear_combination X.conjO (Pr.piT u) * hz + h1
  have h3 := map_dvd (Algebra.norm ℤ) h2
  rw [← eq_intCast (algebraMap ℤ (𝓞 X.E)), ← eq_intCast (algebraMap ℤ (𝓞 X.E)), Algebra.norm_algebraMap,
    Algebra.norm_algebraMap, Int.pow_dvd_pow_iff Module.finrank_pos.ne'] at h3
  have hT := (hPr.T_prime u).two_le
  have h4 : ((Pr.g 0 * Pr.g 1) ^ 2 : ℕ) ∣ Pr.T u - 1 := by
    have h5 : M ∣ Pr.T u - 1 := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub (by omega)]
      exact h3
    exact (Dvd.intro_left _ hM.symm).trans h5
  have h6 := Nat.le_of_dvd (by omega) h4
  have h7 : 2 * 2 ≤ Pr.g 0 * Pr.g 1 := Nat.mul_le_mul (hPr.g_prime 0).two_le (hPr.g_prime 1).two_le
  have h8 := Nat.pow_le_pow_left h7 2
  omega
end GlobalTheory.TilClass
