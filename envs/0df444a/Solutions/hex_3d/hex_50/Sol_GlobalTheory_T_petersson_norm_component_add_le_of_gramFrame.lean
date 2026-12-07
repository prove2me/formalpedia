-- Prove2me | solution 1 for GlobalTheory.T.petersson_norm_component_add_le_of_gramFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:47.748071+00:00
-- url     : https://prove2.me/submissions/4bb77d09-0296-4fdd-ad6f-62c68a4dad22

import Mathlib
import Definitions.hex_3b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrame
import Mathlib
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonNormComponentAddLeOfGramFrameStatement
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_PetAdd_normOn_add_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) {D : D7} (V : (c.F →+* ℂ) → HSp D) (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r) (Z : Comp Xo c) (G : WTZ E), GoodOn U x V dict Z G → ∀ σ (f g : cuspOn U Z G), normOn U x V dict Z G σ (f + g) ≤ normOn U x V dict Z G σ f + normOn U x V dict Z G σ g := by
  first | exact @GlobalTheory.PetAdd.normOn_add_le | exact GlobalTheory.PetAdd.normOn_add_le | (intros; apply GlobalTheory.PetAdd.normOn_add_le <;> assumption)
end _root_.GlobalTheory.T
