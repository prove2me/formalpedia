-- Prove2me | solution 1 for P2M_LateralTheory_E_MayerVietorisSequence_pull_inj_of_iso__c2bc0aa61668
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:55.684935+00:00
-- url     : https://prove2.me/submissions/2dbc776c-4867-452e-ac1b-dca164bd472b

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
import Theorems.hex_3a.hex_66.Thm_LateralTheory_E_MayerVietorisSequence_pull_inv_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
variable (R : Type) [CommRing R]
namespace LateralTheory.E.MayerVietorisSequence
theorem _root_.solution {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) :
    Function.Injective (pull R e F n) := fun x y h => by
  rw [← pull_inv_hom R e F n x, h, pull_inv_hom]
end LateralTheory.E.MayerVietorisSequence
