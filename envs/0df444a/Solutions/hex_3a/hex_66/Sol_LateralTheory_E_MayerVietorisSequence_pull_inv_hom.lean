-- Prove2me | solution 1 for LateralTheory.E.MayerVietorisSequence.pull_inv_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:49:16.0175+00:00
-- url     : https://prove2.me/submissions/8bc82df0-d4fe-4408-b88b-6f8de57dc2bb

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence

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
theorem _root_.solution {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) (x : H R E' F n) :
    pull R (inv e) F n (pull R e F n x) = x := by
  rw [← pull_comp, IsIso.inv_hom_id, pull_id]
end LateralTheory.E.MayerVietorisSequence
