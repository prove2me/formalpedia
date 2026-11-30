-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.sum_orb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:27.702767+00:00
-- url     : https://prove2.me/submissions/8bfc6999-33b9-46b2-b898-555ca74e962e

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_f5.hex_36.Thm_Formalism_MainNotions_OrbitPlaces_sum_zmod
import Theorems.hex_6d.hex_0a.Thm_Formalism_BasicNotions_posPl_inj
import Theorems.hex_f7.hex_73.Thm_Formalism_BasicNotions_posPl_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (p : ℕ) (f : Pl D → ℝ) (R : Finset (Pl D)) (hR : IsReps D p R) :
    ∑ r ∈ R, ∑ s : ZMod (nP D p), f (orbMap D p r s) = ∑ z, f z := by
  have hpos : 0 < nP D p := Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 : ∑ x ∈ R ×ˢ Finset.range (nP D p), f (posPl D p x.1 x.2) = ∑ z : Pl D, f z := by
    refine Finset.sum_bij (fun x _ => posPl D p x.1 x.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨r, a⟩ hx ⟨r', b⟩ hx' h
      rw [Finset.mem_product, Finset.mem_range] at hx hx'
      have hr : r = r' := (hR (posPl D p r a)).unique ⟨hx.1, a, rfl⟩ ⟨hx'.1, b, h.symm⟩
      subst hr
      rw [posPl_inj D p r a b hx.2 hx'.2 h]
    · intro z _
      obtain ⟨r, ⟨hr, e, he⟩, -⟩ := hR z
      exact ⟨(r, e % nP D p), Finset.mem_product.2 ⟨hr, Finset.mem_range.2 (Nat.mod_lt _ hpos)⟩,
        by rw [posPl_mod, he]⟩
  rw [← h1, Finset.sum_product]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact sum_zmod (nP D p) (fun a => f (posPl D p r a))
end Formalism.MainNotions.OrbitPlaces
