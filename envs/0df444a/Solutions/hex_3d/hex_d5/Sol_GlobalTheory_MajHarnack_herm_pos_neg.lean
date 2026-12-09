-- Prove2me | solution 1 for GlobalTheory.MajHarnack.herm_pos_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:38:43.655112+00:00
-- url     : https://prove2.me/submissions/ca981f76-3f29-46aa-ae52-673cad7a6f57

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_73.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MajorantHarnackHolomorphicHalfPlane
import Theorems.hex_f3.hex_18.Thm_GlobalTheory_MajHarnack_ppos_neg
import Theorems.hex_b0.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hermC_ppos_left
import Theorems.hex_7e.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_FD_hermC_zero_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Matrix
open GlobalTheory GlobalTheory.MajHarnack
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.MajHarnack
theorem _root_.solution {x : Frame X.Ψ r} (hx : x ∈ X.dom) (τ : X.Ψ) (u v : Fin r → ℂ) :
    hermC τ.1 X.Gm (X.ppos x τ u) (v - X.ppos x τ v) = 0 := by
  rw [X.hermC_ppos_left hx, ppos_neg X hx, hermC_zero_right]
end GlobalTheory.MajHarnack
