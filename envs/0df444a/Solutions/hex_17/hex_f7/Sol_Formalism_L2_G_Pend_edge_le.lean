-- Prove2me | solution 1 for Formalism.L2.G.Pend.edge_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:23:55.537134+00:00
-- url     : https://prove2.me/submissions/22ae9041-bbcc-4af0-9216-9abf06b301e0

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f5.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_lc_main
import Theorems.hex_50.hex_65.Thm_Formalism_MainNotions_Pf14_isEdge_of_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable (W : Type) {Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
variable {W}
namespace Formalism.L2.G.Pend
theorem _root_.solution [IsDomain W] [IsDiscreteValuationRing W] [IsFractionRing W Qq] {p n' r k : ℕ}
    (hp : Irreducible (p : W)) (hcard : Nat.card (W ⧸ Ideal.span {(p : W)}) = p ^ n') (hp2 : 2 ≤ p) (hn : 0 < n')
    (e : Edge W Qq k) (he : IsEdge p n' r e) : r ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨g, h1, h2, h3⟩ := Formalism.MainNotions.G.LatticeSystems.lc_main p n' r k hp hcard hp2 hn e he
  have hb : IsEdgeBasis p k e g := by
    have hdiag : (fun c : Fin k => if c.val < r then ((p : Qq))⁻¹ else 1) =
        fun c : Fin k => if c.val < k then ((p : Qq))⁻¹ else 1 := by
      funext c
      have c1 : c.val < r := lt_trans c.isLt hlt
      rw [if_pos c1, if_pos c.isLt]
    refine ⟨h1, h2, ?_⟩
    rw [h3, hdiag]
  have he' := Formalism.MainNotions.Pf14.isEdge_of_basis p n' k hp.ne_zero hcard le_rfl e g hb
  have := he.2.2.2.2.symm.trans he'.2.2.2.2
  have h4 := Nat.pow_right_injective hp2 this
  have h5 := Nat.eq_of_mul_eq_mul_left hn h4
  omega
end Formalism.L2.G.Pend
