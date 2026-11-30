-- Prove2me | solution 1 for GlobalTheory.TranslNatural.hasFDerivAt_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:11:35.427705+00:00
-- url     : https://prove2.me/submissions/5353edf7-7073-42c7-89ff-11710faf5638

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
import Theorems.hex_02.hex_7a.Thm_GlobalTheory_TranslNatural_differentiableAt_per

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TranslNatural
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (x : Fl g) {P : Pt E g} (hP : P.1 ∈ B) :
    HasFDerivAt (transl τ x) (dTransl τ x P.1) P := by
  have h1 : HasFDerivAt (fun Q : Pt E g => per (τ Q.1) x)
      ((fderiv ℂ (fun b => per (τ b) x) P.1).comp (ContinuousLinearMap.fst ℂ E (Fin g → ℂ))) P :=
    (differentiableAt_per hτ x hP).hasFDerivAt.comp P hasFDerivAt_fst
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h1)
end GlobalTheory.TranslNatural
