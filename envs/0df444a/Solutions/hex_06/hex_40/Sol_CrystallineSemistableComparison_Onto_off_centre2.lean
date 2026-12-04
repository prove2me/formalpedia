-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.off_centre2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:35:09.939929+00:00
-- url     : https://prove2.me/submissions/996f4277-ec98-416c-9041-e413534fccda

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_95.hex_55.Thm_CrystallineSemistableComparison_Onto_appLE_bij_of_image2
import Theorems.hex_45.hex_75.Thm_CrystallineSemistableComparison_Onto_appLE_congr2
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (B : Blow q i π D d) (A : Z.Opens) (hA : A ≤ B.U) (hAa : IsAffineOpen A) :
    IsAffineOpen (π ⁻¹ᵁ A) ∧ Function.Bijective (π.app A).hom := by
  haveI := B.iso
  have hh : (π ∣_ B.U) ≫ B.U.ι = (π ⁻¹ᵁ B.U).ι ≫ π := morphismRestrict_ι π B.U
  have hr : ((π ∣_ B.U) ≫ B.U.ι).opensRange = B.U := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  have hpre : ((π ∣_ B.U) ≫ B.U.ι) ⁻¹ᵁ A = (π ⁻¹ᵁ B.U).ι ⁻¹ᵁ (π ⁻¹ᵁ A) := congrArg (fun g => g ⁻¹ᵁ A) hh
  have h1 : ((π ∣_ B.U) ≫ B.U.ι) ''ᵁ ((π ⁻¹ᵁ B.U).ι ⁻¹ᵁ (π ⁻¹ᵁ A)) = A := by
    rw [← hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, hr, inf_eq_right.mpr hA]
  have h2 : (π ⁻¹ᵁ B.U).ι ''ᵁ ((π ⁻¹ᵁ B.U).ι ⁻¹ᵁ (π ⁻¹ᵁ A)) = π ⁻¹ᵁ A := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (fun x hx => hA hx)]
  constructor
  · rw [← h2]
    refine (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (π ⁻¹ᵁ B.U).ι).mpr ?_
    refine (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion ((π ∣_ B.U) ≫ B.U.ι)).mp ?_
    rw [h1]
    exact hAa
  · have c1 := appLE_bij_of_image2 ((π ∣_ B.U) ≫ B.U.ι) A _ h1 hpre.ge
    have c2 := appLE_bij_of_image2 (π ⁻¹ᵁ B.U).ι (π ⁻¹ᵁ A) _ h2 le_rfl
    rw [appLE_congr2 hh A ((π ⁻¹ᵁ B.U).ι ⁻¹ᵁ (π ⁻¹ᵁ A)) _ le_rfl,
      ← Scheme.Hom.appLE_comp_appLE (π ⁻¹ᵁ B.U).ι π A (π ⁻¹ᵁ A) _ le_rfl le_rfl,
      CommRingCat.hom_comp, RingHom.coe_comp] at c1
    rw [Scheme.Hom.app_eq_appLE]
    exact (Function.Bijective.of_comp_iff' c2 _).mp c1
end CrystallineSemistableComparison.Onto
