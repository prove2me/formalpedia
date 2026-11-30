-- Prove2me | solution 1 for GlobalTheory.LawOfSquares.smul_single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:56:05.966134+00:00
-- url     : https://prove2.me/submissions/d73cfc10-c9f5-425e-b386-b0da1e69d69f

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_ce.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLatticesStatement
import Definitions.hex_7e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetSpanConjMulIntegralOfIntegralPairingStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLattice
import Theorems.hex_cf.hex_18.Thm_GlobalTheory_BetaEx_mem_std
import Theorems.hex_5c.hex_90.Thm_GlobalTheory_StdHarm_mem_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LawOfSquares
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity GlobalTheory.BetaEx GlobalTheory.ClassScalarCompare
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.LawOfSquares
theorem _root_.solution (m : 𝓞 E) (i : Fin n) : m • (Pi.single i 1 : Fin n → E) ∈ stdLat E n :=
  Submodule.smul_mem _ _ ((mem_std _).2 fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [⟨1, map_one _⟩, ⟨0, map_zero _⟩])
end GlobalTheory.LawOfSquares
