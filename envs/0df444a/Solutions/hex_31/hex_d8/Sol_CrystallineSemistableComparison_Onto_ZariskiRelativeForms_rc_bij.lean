-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.ZariskiRelativeForms.rc_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:20:59.011013+00:00
-- url     : https://prove2.me/submissions/856a7c91-9b2f-4a21-b248-13b1ead86b1a

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
import Theorems.hex_51.hex_c4.Thm_CrystallineSemistableComparison_Onto_ZariskiRelativeForms_upTo_one
import Theorems.hex_01.hex_46.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_exact
import Theorems.hex_cf.hex_8b.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_surj
import Theorems.hex_6a.hex_ca.Thm_CrystallineSemistableComparison_P_five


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.ZariskiRelativeForms
open AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
namespace CrystallineSemistableComparison.Onto.ZariskiRelativeForms
theorem _root_.solution {U U' Q : ObjectProperty C} (hQ : Cosieve Q) (h : U' ≤ U)
    (hb : ∀ n, Function.Bijective ((resU F h).pull n))
    (hc : ∀ n, Function.Bijective ((resU F (U := U ⊓ Q) (V := U' ⊓ Q) fun T hT => And.intro (h T (And.left hT))
      (And.right hT)).pull n)) (n : ℕ) :
    Function.Bijective ((RC.res F hQ h).mapH n) := by
  have hle : U ⊓ Q ≤ U := fun T hT => And.left hT
  have hle' : U' ⊓ Q ≤ U' := fun T hT => And.left hT
  have hcc : U' ⊓ Q ≤ U ⊓ Q := fun T hT => And.intro (h T (And.left hT)) (And.right hT)
  have key := (CrystallineSemistableComparison.P.five (incl F U hQ) (resU F hle).hom (fun n => Subtype.val_injective)
    (res_exact F U Q hQ hle (incl F U hQ) (fun _ _ => rfl)) (res_surj F U Q hQ hle)
    (incl F U' hQ) (resU F hle').hom (fun n => Subtype.val_injective)
    (res_exact F U' Q hQ hle' (incl F U' hQ) (fun _ _ => rfl)) (res_surj F U' Q hQ hle')
    (RC.res F hQ h) (resU F h).hom (resU F hcc).hom (fun _ _ => rfl) (fun _ _ => rfl) 1).2.1
    (fun n => (upTo_one _).2 (hb n)) (fun n => (upTo_one _).2 (hc n)) n
  rw [one_pow] at key
  exact (upTo_one _).1 key
end CrystallineSemistableComparison.Onto.ZariskiRelativeForms
