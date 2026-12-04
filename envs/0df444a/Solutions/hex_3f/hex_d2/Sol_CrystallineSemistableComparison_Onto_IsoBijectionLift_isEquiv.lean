-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.IsoBijectionLift.isEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:33:08.207632+00:00
-- url     : https://prove2.me/submissions/cca7a811-7a1e-41ce-abfe-bbc3672fc1f2

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_2b.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_SiteLaws
import Definitions.hex_18.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_IsoBij
import Theorems.hex_d7.hex_f6.Thm_CrystallineSemistableComparison_Onto_IsoBijectionLift_inU_mono
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_01.hex_4e.Thm_CrystallineSemistableComparison_Onto_CosieveSiteLaws_inU_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
universe w w'
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.IsoBijectionLift
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
variable (π : Y ⟶ Z) (U : Z.Opens) [IsIso (π ∣_ U)]
variable (q : Z ⟶ Spec (CommRingCat.of K))
variable (V : Z.Opens) (hV : V ≤ U)
include hV
namespace CrystallineSemistableComparison.Onto.IsoBijectionLift
theorem _root_.solution (P : ObjectProperty (Thick (smFun Z q))) (P' : ObjectProperty (Thick (smFun Y (π ≫ q))))
    (hP : Cosieve P) (hPV : ∀ T, P T → inU q V T) (hP' : ∀ T, P' T → P ((smS π rfl).G.obj T))
    (hP'' : ∀ T, P ((smS π rfl).G.obj T) → P' T) :
    (P.lift (P'.ι ⋙ (smS π rfl).G) fun T => hP' _ T.property).IsEquivalence := by
  have hY : ∀ T, P' T → inU (π ≫ q) (π ⁻¹ᵁ U) T := fun T hT =>
    inU_mono (π ≫ q) (Scheme.Hom.preimage_mono π hV) T ((CosieveSiteLaws.inU_pull q π V T).2 (hPV _ (hP' T hT)))
  refine { faithful := ⟨fun {X X'} f f' hf => ?_⟩, full := ⟨fun {X X'} g => ?_⟩, essSurj := ⟨fun X => ?_⟩ }
  · apply ObjectProperty.hom_ext
    exact Thick.Hom.ext (congrArg (fun k => k.hom.φ) hf) (funext fun j => j.elim)
  · refine ⟨ObjectProperty.homMk (pre π U q (hY _ X.property) (hY _ X'.property) g.hom), ?_⟩
    apply ObjectProperty.hom_ext
    exact Thick.Hom.ext rfl (funext fun j => j.elim)
  · obtain ⟨T, hT⟩ := X
    have hTU : ⊤ ≤ CosieveSiteLaws.ptZ q T ⁻¹ᵁ U := inU_mono q hV T (hPV T hT)
    have hL : P' (liftT π U q T hTU) := hP'' _ (hP (liftIso π U q T hTU).inv hT)
    exact ⟨⟨liftT π U q T hTU, hL⟩, ⟨P.isoMk (liftIso π U q T hTU)⟩⟩
end CrystallineSemistableComparison.Onto.IsoBijectionLift
