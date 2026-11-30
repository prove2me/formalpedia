-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.c2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:57.408152+00:00
-- url     : https://prove2.me/submissions/f318226d-48bc-4554-a78f-cf98fa384acb

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_5a.hex_c0.Thm_LateralTheory_E_L_prim_locPf_loc_of_span
import Theorems.hex_6e.hex_55.Thm_LateralTheory_E_L_prim_locPf_eq_of_unit_kill

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution (hA : AlgPow) (q : ℕ) [NeZero q] (U : Scheme.{0}) (ζ ξ : Prim q Γ(U, ⊤)) :
    Loc U fun _ g => ∃ a : (ZMod q)ˣ, g.appTop.hom ξ.1 = g.appTop.hom ζ.1 ^ (a : ZMod q).val := by
  obtain ⟨s, hs, hf⟩ := hA q Γ(U, ⊤) ζ ξ
  refine loc_of_span s hs fun f hfs V g hu => ?_
  obtain ⟨a, n, hn⟩ := hf f hfs
  exact ⟨a, by rw [eq_of_unit_kill g.appTop.hom hn hu, map_pow]⟩
end LateralTheory.E.L_prim_locPf
