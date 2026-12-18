-- Prove2me | solution 1 for GlobalTheory.BalRankSym.two_mul_finrank_balForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:58:47.159481+00:00
-- url     : https://prove2.me/submissions/3e5e061e-64b3-4b00-8ed3-bc51d01700a6

import Mathlib
import Definitions.hex_9a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBalBil
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_c7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulFinrankBalancedSymmIntBilinForms
import Theorems.hex_e0.hex_65.Thm_GlobalTheory_BalRankSym_symPart_antiPart_injective
import Theorems.hex_98.hex_92.Thm_GlobalTheory_BalRankSym_symIncl_rtPart_injective
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.BalRankSym
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X]
variable {H X}
namespace GlobalTheory.BalRankSym
theorem _root_.solution (H : Host E) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Free ℤ X]
    [Module.Finite ℤ X] :
    2 * Module.finrank ℤ (balForms H.bar X) = Module.finrank ℤ (GlobalTheory.BalRank.balBil H.bar X) := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (symPart_antiPart_injective (H := H) (X := X))
  have h2 := LinearMap.finrank_le_finrank_of_injective (symIncl_rtPart_injective (H := H) (X := X))
  rw [Module.finrank_prod] at h1 h2
  omega
end GlobalTheory.BalRankSym
