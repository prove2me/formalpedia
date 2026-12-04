-- Prove2me | solution 1 for GlobalTheory.Size.SupWord.ws_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:16.291486+00:00
-- url     : https://prove2.me/submissions/d69a75fa-c365-40d7-b688-47aac145fc88

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupNormWordSumSubLeAndDerivativeCost
import Theorems.hex_7f.hex_01.Thm_GlobalTheory_Size_SupWord_word_smul
import Theorems.hex_64.hex_47.Thm_GlobalTheory_Size_wordSum_eq_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped ENNReal
open GlobalTheory GlobalTheory.Size GlobalTheory.Size.SupWord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {f f' : WO V W → ℂ}
  {p : (WO V W → ℂ) → ℝ≥0∞}
namespace GlobalTheory.Size.SupWord
theorem _root_.solution (hp : ∀ (c : ℂ) g, p (c • g) = ‖c‖ₑ * p g) (k : ℕ) (c : ℂ) (f : WO V W → ℂ) :
    wordSum (heisDer ψ θ) p k (c • f) = ‖c‖ₑ * wordSum (heisDer ψ θ) p k f :=
  wordSum_eq_mul fun l => by rw [word_smul]; exact hp _ _
end GlobalTheory.Size.SupWord
