-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.FieldZ.ex_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:05:57.466781+00:00
-- url     : https://prove2.me/submissions/818d95bc-1ef6-497a-a867-6d673f18a726

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Theorems.hex_31.hex_0e.Thm_LateralTheory_E_E8_TwSec_FieldZ_unit_unique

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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]
namespace LateralTheory.E.E8.TwSec.FieldZ
theorem _root_.solution (j : ℤ) (ζ ξ : Prim q K) (u : (ZMod q)ˣ) (h : ξ.1 = ζ.1 ^ (u : ZMod q).val) :
    ex j ζ ξ = ((u ^ j : (ZMod q)ˣ) : ZMod q) := by
  have he : ∃ u : (ZMod q)ˣ, ξ.1 = ζ.1 ^ (u : ZMod q).val := ⟨u, h⟩
  unfold ex
  rw [dif_pos he, unit_unique ζ (he.choose_spec.symm.trans h)]
end LateralTheory.E.E8.TwSec.FieldZ
