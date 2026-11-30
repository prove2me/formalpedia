-- Prove2me | solution 1 for GlobalTheory.HilbGlue.restrictIso_natural
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:20:21.529823+00:00
-- url     : https://prove2.me/submissions/ec516d9a-e2b7-40f0-a874-6a9fa004c4f1

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_38.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertFunctorLocalRepresentingDataOfRestrict
import Theorems.hex_97.hex_da.Thm_GlobalTheory_HilbGlue_restrictIso_hom_fst
import Theorems.hex_e3.hex_f7.Thm_GlobalTheory_HilbGlue_restrictIso_hom_snd
import Theorems.hex_9f.hex_8e.Thm_GlobalTheory_HilbGlue_restrictIso_inv_snd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc (attr := simp)] GlobalTheory.HilbGlue.restrictIso_hom_fst
attribute [reassoc (attr := simp)] GlobalTheory.HilbGlue.restrictIso_hom_snd
attribute [reassoc (attr := simp)] GlobalTheory.HilbGlue.restrictIso_inv_snd

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbGlue
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch
variable {S Z : Scheme.{0}} (z : Z ⟶ S) (W : S.Opens)
namespace GlobalTheory.HilbGlue
theorem _root_.solution {Y H : Scheme.{0}} (b : Y ⟶ W.toScheme) (h : H ⟶ W.toScheme) (c : Y ⟶ H)
    (hc : c ≫ h = b) (w : c ≫ h ≫ W.ι = b ≫ W.ι) :
    pullback.map (z ∣_ W) b (z ∣_ W) h (𝟙 _) c (𝟙 _) (by simp) (by rw [Category.comp_id, hc]) ≫
      (restrictIso z W h).hom = (restrictIso z W b).hom ≫ bc z c (h ≫ W.ι) (b ≫ W.ι) w := by
  apply pullback.hom_ext
  · simp only [bc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc, Category.comp_id,
      restrictIso_hom_fst_assoc, restrictIso_hom_fst]
  · simp only [bc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc, Category.comp_id,
      restrictIso_hom_snd_assoc, restrictIso_hom_snd]
end GlobalTheory.HilbGlue
