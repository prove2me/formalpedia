-- Prove2me | solution 2 for GlobalTheory.WeightOrderLemmas.fw_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:09.79149+00:00
-- url     : https://prove2.me/submissions/8a31ce24-6d6f-4869-80db-ca7e6bac2fb4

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
theorem solution (t : Ix) (i : Fin Dw.q) (b : Fin n) :
    fw Dw he ((t, Sum.inr i), b) = ⟨ComplexEmbedding.conjugate (pl t), Fin.cast (mult_conj Dw he _).symm i, b⟩ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
