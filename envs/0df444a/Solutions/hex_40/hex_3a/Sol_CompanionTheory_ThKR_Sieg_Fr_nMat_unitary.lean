-- Prove2me | solution 1 for CompanionTheory.ThKR.Sieg.Fr.nMat_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:15:34.618568+00:00
-- url     : https://prove2.me/submissions/e1155711-d244-4c2e-a27a-4a74d8ec4ece

import Definitions.hex_c9.hex_fb.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelHaar
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_3a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharEqOfIsOpenEmbeddingRestrictStatement
import Definitions.hex_32.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddEquivAddHaarCharProdCongrStatement
import Definitions.hex_d9.hex_e5.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelMod
import Theorems.hex_c9.hex_e5.Thm_CompanionTheory_ThKR_Sieg_Fr_eich_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open scoped NNReal ENNReal Pointwise
open CompanionTheory CompanionTheory.ThKR CompanionTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
variable [Invertible (2 : R)]
namespace CompanionTheory.ThKR.Sieg
namespace Fr
theorem _root_.solution (h : Fr s J X Y) (x : Heis h.β) : cT s (h.nMat x) * J * h.nMat x = J :=
  h.eich_unitary x.1.2.1 (by
    rw [cT_sub, cT_smul, s_half, h.swap, show cT s x.2.1 = -x.2.1 from x.2.2]
    conv_lhs => enter [2]; rw [← half_add (cT s x.1.1 * J * x.1.1)]
    abel)
end Fr
end CompanionTheory.ThKR.Sieg
