-- Prove2me | solution 1 for GlobalTheory.ExportFromInputs.isLatIn_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:11.520479+00:00
-- url     : https://prove2.me/submissions/adf7c9af-88a7-430d-81e3-eadbd2257b22

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_8b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCommensurableOfIsLatIn
import Definitions.hex_07.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LenRBaseChangeSubquotient
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_c2.hex_95.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_MemTypeSubspaceIffUnipotentCharacter
import Definitions.hex_9a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLatInOfIndexLe
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ExportFromInputs_isLatIn_of_span
import Theorems.hex_4b.hex_5b.Thm_GlobalTheory_TwistInputsTest_goodPart_le_typeSubspace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.ExportFromInputs
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
open GlobalTheory.TwistInputsTest
namespace GlobalTheory.ExportFromInputs
theorem _root_.solution (i : X.Tw) (j : ℕ) (b : Bool) (hfg : (Mall Y i j b).FG)
    (hsp : Submodule.span (FractionRing (X.O i)) (Mall Y i j b : Set (Y.Fm i j b)) = Fm0 Y i j b) :
    IsLatIn (Mall Y i j b ⊓ (V0 Y i j b).restrictScalars (X.O i)) ((V0 Y i j b).restrictScalars (X.O i)) := by
  refine ⟨hfg.of_le inf_le_left, inf_le_right, fun x hx => ?_⟩
  obtain ⟨c, hc, h⟩ := (isLatIn_of_span hfg hsp).2.2 x (goodPart_le_typeSubspace Y i j b hx)
  exact ⟨c, hc, h, Submodule.smul_mem _ c hx⟩
end GlobalTheory.ExportFromInputs
