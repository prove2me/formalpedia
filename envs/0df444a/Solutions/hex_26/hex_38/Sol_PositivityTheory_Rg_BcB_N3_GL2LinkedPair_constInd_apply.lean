-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.GL2LinkedPair.constInd_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:04.286482+00:00
-- url     : https://prove2.me/submissions/299adf84-2ce7-45f4-9225-59c90f1629cd

import Definitions.hex_0f.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2Intertwining
import Definitions.hex_78.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoUnramTwistOfNoInert
import Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTorusEigenformOfCompactTorusEigenvector
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.GL2LinkedPair
open PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.Rg.BcB.N3.GL2LinkedPair
theorem _root_.solution (P : Subgroup (GL (Fin n) k)) (σ : Representation ℂ P W) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ)
    (w0 : W) (hw : ∀ p : P, σ p w0 = (detChar (Fin n) χ (p : GL (Fin n) k) : ℂ) • w0) (x : GL (Fin n) k) :
    (constInd P σ χ hχ w0 hw).1.1 x = (detChar (Fin n) χ x : ℂ) • w0 := rfl
end PositivityTheory.Rg.BcB.N3.GL2LinkedPair
