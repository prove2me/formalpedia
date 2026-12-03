-- Prove2me | solution 1 for GlobalTheory.EtC.PrCx.pr_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:12:50.466951+00:00
-- url     : https://prove2.me/submissions/d15d27e0-f66e-46c0-9671-89d7f35a6f78

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AlternatingSumZero
import Definitions.hex_2b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismChainComplexBoundaryIdentities
import Theorems.hex_ea.hex_2a.Thm_GlobalTheory_EtC_PrCx_d_d
import Theorems.hex_86.hex_20.Thm_GlobalTheory_EtC_PrCx_d_push
import Theorems.hex_02.hex_02.Thm_GlobalTheory_EtC_PrCx_bd_bd
import Theorems.hex_a0.hex_1f.Thm_GlobalTheory_EtC_PrCx_d_bd
import Theorems.hex_a9.hex_14.Thm_GlobalTheory_EtC_PrCx_deg_d
import Theorems.hex_07.hex_a3.Thm_GlobalTheory_EtC_PrCx_deg_bd
import Theorems.hex_9f.hex_cc.Thm_GlobalTheory_EtC_PrCx_deg_aw
import Theorems.hex_59.hex_7a.Thm_GlobalTheory_EtC_PrCx_deg_wa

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
theorem _root_.solution :
    (∀ N (c : Pr N →₀ ℤ), Pr.d N (Pr.d N c) = 0) ∧
    (∀ {N M : ℕ} (θ : SimplexCategory.mk N ⟶ SimplexCategory.mk M) c, Pr.d M (Pr.push θ c) = Pr.push θ (Pr.d N c)) ∧
    (∀ N k (c : Pr N →₀ ℤ), Pr.Deg (k + 1) c → Pr.Deg k (Pr.d N c)) ∧
    (∀ N k (c : Pr N →₀ ℤ), Pr.Deg k c → Pr.Deg k (Pr.bd c)) ∧
    (∀ N (c : Pr N →₀ ℤ), Pr.bd (Pr.bd c) = 0) ∧
    (∀ N (c : Pr N →₀ ℤ), Pr.d (N + 1) (Pr.bd c) = Pr.bd (Pr.d N c)) ∧
    ∀ N, Pr.Deg N (Pr.aw N) ∧ Pr.Deg N (Pr.wa N) :=
  ⟨fun _ c => d_d c, fun θ c => d_push θ c, fun _ k c h => deg_d k c h, fun _ k c h => deg_bd k c h,
    fun _ c => bd_bd c, fun _ c => d_bd c, fun N => ⟨deg_aw N, deg_wa N⟩⟩
end GlobalTheory.EtC.PrCx
