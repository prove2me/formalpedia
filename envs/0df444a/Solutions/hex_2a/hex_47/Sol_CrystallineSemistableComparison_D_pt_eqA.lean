-- Prove2me | solution 1 for CrystallineSemistableComparison.D.pt_eqA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:12.483519+00:00
-- url     : https://prove2.me/submissions/da84466f-d06b-4c46-87a2-2a08e1f9368f

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_0f.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TensCompl
import Definitions.hex_8e.hex_ed.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PerfectoidProd
import Definitions.hex_4e.hex_72.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_CechTens
import Definitions.hex_05.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SpanMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open CrystallineSemistableComparison CrystallineSemistableComparison.D
namespace CrystallineSemistableComparison.D
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (P : Polynomial A) :
    Pt φ (eqA P) ↔ ∃ x, (P.map φ).IsRoot x := by
  have e : ∀ y : Fin 3 → B, MvPolynomial.eval₂ φ y (Polynomial.aeval (MvPolynomial.X 0) P) = (P.map φ).eval (y 0) := by
    intro y
    induction P using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n a => simp [Polynomial.aeval_monomial]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y 0, (e y).symm.trans (hy _ rfl)⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun _ => x, fun q hq => by rw [show q = _ from hq, e]; exact hx⟩
end CrystallineSemistableComparison.D
