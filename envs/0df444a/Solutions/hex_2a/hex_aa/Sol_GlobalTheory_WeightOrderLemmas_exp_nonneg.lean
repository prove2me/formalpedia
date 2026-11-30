-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.exp_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:16:41.478238+00:00
-- url     : https://prove2.me/submissions/8fb220e3-a56c-4d73-a1f1-e041141d4071

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula
import Theorems.hex_b6.hex_ac.Thm_GlobalTheory_WeightOrderLemmas_mu_eq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open NumberField Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (Dw : Datum H) {n : ℕ} {Ix : Type} [Fintype Ix]
  {pl : Ix → (E →+* ℂ)} (he : IsEnum H pl)
include he
variable {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (h : Dw.p + Dw.q ≤ n) {a : (E →+* ℂ) × ℕ → ℕ} {s : Ix → ℤ} {lam : Ix → DomWeight n}
    (hw : WtIs Dw pl a s lam) (hn : 0 < n) (t : Ix) : 0 ≤ (degC Dw pl a t : ℤ) + (lam t).detShift - s t := by
  have := mu_eq Dw he h hw t ⟨n - 1, by omega⟩
  rw [DomWeight.detShift, dif_pos hn]
  omega
end GlobalTheory.WeightOrderLemmas
