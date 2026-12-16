-- Prove2me | solution 1 for GlobalTheory.PolCell.classMin_le_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:32:35.959337+00:00
-- url     : https://prove2.me/submissions/f9f6a164-fdaf-44e6-8047-c868636bcd3b

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DicksonExistsFiniteSubfamilyBelowStatement
import Definitions.hex_c4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrictlyConcavePolFanConeRealFormsStatement
import Definitions.hex_b2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedPsdRationalRadicalConeSubsetIntConeStatement
import Definitions.hex_bb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntFormDominatingPolFanBaseClassMinMeans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolCell
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.PolCell
theorem _root_.solution (M : ℕ) {n : ℕ} {B : (Fin n → ℤ) → (Fin n → ℤ) → ℝ} (hB : ∀ x, 0 ≤ B x x)
    {y : Fin n → ZMod (M + 1)} {x : Fin n → ℤ} (hx : redV M x = y) : classMin M B y ≤ B x x :=
  csInf_le ⟨0, by rintro _ ⟨b, -, rfl⟩; exact hB b⟩ ⟨x, hx, rfl⟩
end GlobalTheory.PolCell
