-- Prove2me | solution 1 for GlobalTheory.K5.Decomp.exists_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:41:33.264733+00:00
-- url     : https://prove2.me/submissions/731039bf-bb5b-4f6c-a3a5-18b2f1834db0

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_f3.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsQRootPolyOfFixedGeometricStabilizerStatement
import Definitions.hex_c4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralCoeffsOfGeometricFixedQExpansionStatement
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerIntegerDecompositionByTau
import Theorems.hex_b6.hex_60.Thm_GlobalTheory_K5_Decomp_exists_pow_eq_zeta_one
import Theorems.hex_f5.hex_7a.Thm_GlobalTheory_K5_Decomp_isInt_zeta
import Theorems.hex_54.hex_f2.Thm_GlobalTheory_K5_Decomp_ggeo_zeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Decomp
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Decomp
theorem _root_.solution (T : Tower p Ω) (N j : ℕ) (hj0 : 0 < j) (hjN : j < p ^ N) :
    ∃ s : Ω, IsInt p s ∧ (∀ g ∈ Ggeo p Ω, g s = s) ∧ s * (T.ζ N ^ j - 1) = T.ζ 1 - 1 := by
  obtain ⟨e, he⟩ := exists_pow_eq_zeta_one T N j hj0 hjN
  refine ⟨∑ i ∈ Finset.range e, (T.ζ N ^ j) ^ i, ?_, ?_, ?_⟩
  · exact IsIntegral.sum _ fun i _ => ((isInt_zeta T N).pow j).pow i
  · intro g hg
    simp only [map_sum, map_pow, ggeo_zeta T N hg]
  · rw [geom_sum_mul, he]
end GlobalTheory.K5.Decomp
