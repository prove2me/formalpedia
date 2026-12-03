-- Prove2me | solution 1 for GlobalTheory.EtC.PrCx.deg_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:04:26.679385+00:00
-- url     : https://prove2.me/submissions/d1a7645a-a982-43fa-bebb-e8ad14e131bc

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_4f.hex_11.Thm_GlobalTheory_EtC_PrCx_deg_iff
import Theorems.hex_88.hex_7a.Thm_GlobalTheory_EtC_PrCx_deg_push

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrCx
open SimplexCategory Finsupp
namespace GlobalTheory.EtC.PrCx
theorem _root_.solution {N : ℕ} (k : ℕ) (c : Pr N →₀ ℤ) (hc : Pr.Deg k c) : Pr.Deg k (Pr.bd c) := by
  have h : ∀ θ : SimplexCategory.mk N ⟶ SimplexCategory.mk (N + 1),
      Pr.push θ c ∈ supported ℤ ℤ {z : Pr (N + 1) | z.1 + z.2.1 = k} :=
    fun θ => (deg_iff k _).1 (deg_push θ k c hc)
  rw [deg_iff, Pr.bd]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h _)
end GlobalTheory.EtC.PrCx
