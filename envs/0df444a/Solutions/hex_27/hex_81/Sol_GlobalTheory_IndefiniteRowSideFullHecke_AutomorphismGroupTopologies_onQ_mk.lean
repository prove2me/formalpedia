-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies.onQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:28:43.805472+00:00
-- url     : https://prove2.me/submissions/6aec72ff-d736-472c-8a8d-1b87202627b5

import Mathlib
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
import Definitions.hex_b6.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_CuspFormLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open scoped TensorProduct
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra F E] {r : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
theorem _root_.solution (V : HSpace E r) (φ : GA F V → ℂ) (h : ∀ γ ∈ ratG F V, ∀ g, φ (γ * g) = φ g) (g : GA F V) :
    onQ F V φ (autMk F V g) = φ g := by
  have e : (QuotientGroup.rightRel (ratG F V)) g (Quotient.out (autMk F V g)) :=
    Quotient.exact (Quotient.out_eq (autMk F V g)).symm
  rw [QuotientGroup.rightRel_apply] at e
  rw [← h _ e g, inv_mul_cancel_right, onQ]
end GlobalTheory.IndefiniteRowSideFullHecke.AutomorphismGroupTopologies
