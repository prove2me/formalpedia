-- Prove2me | solution 1 for LateralTheory.E.LeafTermsPf.finite_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:39.937282+00:00
-- url     : https://prove2.me/submissions/87397d3e-84d7-43ee-ae02-87622e1514f9

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
import Theorems.hex_1b.hex_84.Thm_LateralTheory_E_LeafTermsPf_HKpull_comp
import Theorems.hex_f4.hex_b8.Thm_LateralTheory_E_LeafTermsPf_HKpull_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafTermsPf
theorem _root_.solution {K L : Cx R} (s : K ⟶ L) (t : L ⟶ K) (h : s ≫ t = 𝟙 K) (F : Shv R) (n : ℤ)
    (hL : Finite (HK R L F n)) : Finite (HK R K F n) :=
  Finite.of_surjective (HK.pull R s F n) (fun x =>
    ⟨HK.pull R t F n x, by rw [← HKpull_comp, h, HKpull_id]⟩)
end LateralTheory.E.LeafTermsPf
