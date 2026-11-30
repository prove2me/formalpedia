-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurRedPf.inv_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:46.768256+00:00
-- url     : https://prove2.me/submissions/d40aaa2e-af17-4e44-b1b6-cf5cf2bf2e81

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurRedPf
open PurPf
namespace LateralTheory.CohomologicalPurity.PurRedPf
theorem _root_.solution (q r : ℕ) {E E' : Spc} (f : E ⟶ E') (n i : ℤ)
    (hq : Function.Bijective (pull (ZMod q) f (tw q i) n)) (hr : Function.Bijective (pull (ZMod r) f (tw r i) n))
    (y : Ht q E n i) :
    (AddEquiv.ofBijective _ hr).symm (red q r E n i y) = red q r E' n i ((AddEquiv.ofBijective _ hq).symm y) := by
  apply hr.1
  rw [AddEquiv.ofBijective_apply_symm_apply]
  rw [GlobalTheory.EtC.pull_red]
  congr 1
  exact ((AddEquiv.ofBijective _ hq).apply_symm_apply y).symm
end LateralTheory.CohomologicalPurity.PurRedPf
