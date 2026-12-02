-- Prove2me | solution 1 for Formalism.L2.G.Pend.det_dD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:20.809227+00:00
-- url     : https://prove2.me/submissions/23e06a92-d3d1-4501-8084-bcf278e9a1d5

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq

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
theorem _root_.solution (p r k : ℕ) (hr : r ≤ k) : (Formalism.MainNotions.Pf14.dD Qq p r k).det = (p : Qq) ^ (-(r : ℤ)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  unfold Formalism.MainNotions.Pf14.dD
  rw [Matrix.det_diagonal, Fin.prod_univ_eq_prod_range (fun i => if i < r then ((p : Qq))⁻¹ else 1) (r + d),
    Finset.prod_range_add]
  have h1 : ∏ x ∈ Finset.range r, (if x < r then ((p : Qq))⁻¹ else 1) = ((p : Qq))⁻¹ ^ r := by
    calc ∏ x ∈ Finset.range r, (if x < r then ((p : Qq))⁻¹ else 1)
        = ∏ x ∈ Finset.range r, ((p : Qq))⁻¹ :=
          Finset.prod_congr rfl fun x hx => if_pos (Finset.mem_range.mp hx)
      _ = ((p : Qq))⁻¹ ^ r := by rw [Finset.prod_const, Finset.card_range]
  have h2 : ∏ x ∈ Finset.range d, (if r + x < r then ((p : Qq))⁻¹ else 1) = 1 :=
    Finset.prod_eq_one fun x _ => if_neg (by omega)
  rw [h1, h2, mul_one, zpow_neg, zpow_natCast, inv_pow]
end Formalism.L2.G.Pend
