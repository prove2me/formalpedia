-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_principal_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:51:32.079618+00:00
-- url     : https://prove2.me/submissions/43f357d7-2ed4-47b1-9863-cba12603102f

import Mathlib
import Definitions.hex_21.hex_85.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheaf
import Definitions.hex_53.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorSheafIso
import Theorems.hex_7d.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_divisorSheaf_hom_eq_mul
import Theorems.hex_22.hex_71.Thm_GroundTheory_Arith_SchemeCoh_sub_le_ord_of_hom
import Theorems.hex_ea.hex_2f.Thm_GroundTheory_Arith_SchemeCoh_WeilDivisor_exists_local_equation
import Theorems.hex_88.hex_7f.Thm_GroundTheory_Arith_SchemeCoh_principalDivisor_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsLocallyFactorial X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {D E : WeilDivisor X} (e : divisorSheaf D ≅ divisorSheaf E) :
    ∃ c : (X.functionField)ˣ, D - E = principalDivisor (Additive.ofMul c) := by
  obtain ⟨c, hc⟩ := divisorSheaf_hom_eq_mul e.hom
  obtain ⟨c', hc'⟩ := divisorSheaf_hom_eq_mul e.inv
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨U, g, hxU, hg⟩ := WeilDivisor.exists_local_equation D x
  have hg' : ∀ Z : PrimeDivisor X, Z.point ∈ U → Z.ord (g : X.functionField) = D Z :=
    fun Z hZ => (principalDivisor_apply g Z).symm.trans (hg Z hZ)
  set s := localBasis D U g hg'
  have hid := congrArg (fun φ : divisorSheaf D ⟶ divisorSheaf D =>
    ((φ.val.app (op U)).hom s : divisorSections D U).1 ⟨x, hxU⟩) e.hom_inv_id
  have e1 := hc' (op U) ((e.hom.val.app (op U)).hom s) ⟨x, hxU⟩
  have e2 := hc (op U) s ⟨x, hxU⟩
  have hid' : s.1 ⟨x, hxU⟩ * c * c' = s.1 ⟨x, hxU⟩ := by
    rw [← e2]
    exact e1.symm.trans hid
  have hcc' : c * c' = 1 := by
    have hs0 : s.1 ⟨x, hxU⟩ ≠ 0 := Units.ne_zero g⁻¹
    rw [mul_assoc] at hid'
    exact (mul_right_eq_self₀.mp hid').resolve_right hs0
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcc'
  have hc'0 : c' ≠ 0 := right_ne_zero_of_mul_eq_one hcc'
  refine ⟨Units.mk c c' hcc' (by rw [mul_comm]; exact hcc'), ?_⟩
  ext Z
  simp only [Finsupp.coe_sub, Pi.sub_apply, principalDivisor_apply]
  have h1 := sub_le_ord_of_hom e.hom hc0 hc Z
  have h2 := sub_le_ord_of_hom e.inv hc'0 hc' Z
  have h3 := Z.ord_mul hc0 hc'0
  rw [hcc', PrimeDivisor.ord_one] at h3
  omega
end GroundTheory.Arith.SchemeCoh
