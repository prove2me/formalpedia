-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.fw_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:33:51.259651+00:00
-- url     : https://prove2.me/submissions/36dc80b0-b6e1-44a3-9b2f-31c95841642b

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula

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
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution (t : Ix) (i : Fin Dw.q) (b : Fin n) :
    fw Dw he ((t, Sum.inr i), b) = ⟨ComplexEmbedding.conjugate (pl t), Fin.cast (mult_conj Dw he _).symm i, b⟩ := rfl
end GlobalTheory.WeightOrderLemmas
