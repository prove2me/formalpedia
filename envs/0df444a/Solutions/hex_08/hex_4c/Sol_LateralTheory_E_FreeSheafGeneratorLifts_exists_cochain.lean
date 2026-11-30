-- Prove2me | solution 1 for LateralTheory.E.FreeSheafGeneratorLifts.exists_cochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:56.761525+00:00
-- url     : https://prove2.me/submissions/71b61b81-d569-415c-b710-4661b57fff2f

import Definitions.hex_3a.hex_84.Def_Development_EtaleCohomology_EtaleSheaves_LeafHAWBounds
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_2d.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_WeightBoundsExistence
import Theorems.hex_a4.hex_8d.Thm_LateralTheory_E_FreeSheafGeneratorLifts_freeLift_gen
import Theorems.hex_96.hex_72.Thm_LateralTheory_E_FreeSheafGeneratorLifts_comp_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib LateralTheory.E.LeafHtpyAWPf
open LateralTheory LateralTheory.E LateralTheory.E.FreeSheafGeneratorLifts
variable {R : Type} [CommRing R]
variable {K : Cx R} {E : Spc} {k : ℤ}
  (F : ∀ (N : ℕ) (w : ℤ), -(N : ℤ) + k = w → ∀ U : Scheme.{0}, Sx E N U → Sec (K.X w) U)
  (hF : ∀ (N : ℕ) (w : ℤ) (h : -(N : ℤ) + k = w) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sx E N U),
    Sec.res g (F N w h U x) = F N w h V ((E.obj (op (SimplexCategory.mk N))).map g.op x))
include hF
namespace LateralTheory.E.FreeSheafGeneratorLifts
theorem _root_.solution : ∃ η : Cochain ((chains R).obj E) K k,
    ∀ (N : ℕ) (w : ℤ) (h : -(N : ℤ) + k = w) (U : Scheme.{0}) (x : Sx E N U), ev η N w h U x = F N w h U x := by
  refine ⟨Cochain.mk fun p q hpq => if hp : p ≤ 0 then
    (((chains R).obj E).XIsoOfEq (by omega : p = -(((-p).toNat : ℕ) : ℤ))).hom ≫ comp F hF (-p).toNat q (by omega)
    else 0, fun N w h U x => ?_⟩
  unfold ev
  rw [Cochain.mk_v, dif_pos (by omega), comp_cast F hF N _ (by omega) _ w h, comp, Iso.inv_hom_id_assoc]
  exact freeLift_gen _ _ _ _ U x
end LateralTheory.E.FreeSheafGeneratorLifts
