-- Prove2me | solution 1 for GlobalTheory.T.pnorm_le_exp_neg_of_mem_SS_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T00:04:10.380047+00:00
-- url     : https://prove2.me/submissions/36de1eac-ec8e-4815-b6c8-845f10f53b9f

import Mathlib
import Definitions.hex_99.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspPnormLeExpNegOfIsIso
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_f9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CuspPnormLeExpNegOfIsIsoStatement
import Theorems.hex_cd.hex_b4.Thm_GlobalTheory_cusp_pnorm_le_exp_neg_of_isIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (la : Wt X.Ψ N) (P : Frame X.Ψ N → ℂ) (ξ : Fin N → E), P ∈ X.SS la → X.IsIso ξ → ∃ C c : ℝ, 0 < c ∧ ∀ x ∈ X.dom, ∀ t : ℝ, 1 ≤ t → (∀ τ, t ≤ X.tt ξ x τ) → X.pnorm la P x ≤ C * Real.exp (-c * t) := by
  first | exact @GlobalTheory.cusp_pnorm_le_exp_neg_of_isIso | exact GlobalTheory.cusp_pnorm_le_exp_neg_of_isIso | (intros; apply GlobalTheory.cusp_pnorm_le_exp_neg_of_isIso <;> assumption)
end _root_.GlobalTheory.T
